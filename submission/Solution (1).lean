import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Matrix

universe u

namespace PhysicsCommons.PC007057

noncomputable section

abbrev Labeling (n : ℕ) := Fin n → Bool
abbrev ProductBasis (d n : ℕ) := Fin n → Fin d

def IsUnitVector {d : ℕ} (ψ : Fin d → ℂ) : Prop :=
  (∑ a, Complex.normSq (ψ a)) = 1

def squaredOverlap {d : ℕ} (ψ φ : Fin d → ℂ) : ℝ :=
  Complex.normSq (∑ a, star (ψ a) * φ a)

/-- Coefficients of the product of the local preparations in the product basis. -/
def productState {d n : ℕ} (ψ φ : Fin d → ℂ) (s : Labeling n)
    (v : ProductBasis d n) : ℂ :=
  ∏ i : Fin n, if s i then φ (v i) else ψ (v i)

structure POVM (d n k : ℕ) where
  effect : Fin k → Matrix (ProductBasis d n) (ProductBasis d n) ℂ
  positive : ∀ j, (effect j).PosSemidef
  complete : (∑ j, effect j) = 1

def bornProbability {d n k : ℕ} (E : POVM d n k) (v : ProductBasis d n → ℂ)
    (j : Fin k) : ℝ :=
  (dotProduct (star v) ((E.effect j).mulVec v)).re

/-- Preparation measures on the measurable space of the complete joint ontic state. -/
structure OntologicalModel (n : ℕ) (Ω : Type u) [MeasurableSpace Ω] where
  prepare : Labeling n → Measure Ω
  probability : ∀ s, IsProbabilityMeasure (prepare s)

variable {d n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- Each joint POVM has one response kernel for all preparation strings. -/
def OntologicalModel.HasBornRule (M : OntologicalModel n Ω) (ψ φ : Fin d → ℂ) : Prop :=
  ∀ (k : ℕ) (E : POVM d n k), ∃ response : Fin k → Ω → ℝ≥0∞,
    (∀ j, Measurable (response j)) ∧
    (∀ ω, (∑ j, response j ω) = 1) ∧
    (∀ s j, (∫⁻ ω, response j ω ∂(M.prepare s)).toReal =
      bornProbability E (productState ψ φ s) j)

/-- The unnormalized mixture of all equally likely preparation strings. -/
def OntologicalModel.totalMeasure (M : OntologicalModel n Ω) : Measure Ω :=
  ∑ s : Labeling n, M.prepare s

/-- The fair prior cancels in the density of the joint label and ontic state
relative to the ontic marginal. -/
def OntologicalModel.posterior (M : OntologicalModel n Ω) (s : Labeling n)
    (ω : Ω) : ℝ≥0∞ :=
  (M.prepare s).rnDeriv M.totalMeasure ω

def OntologicalModel.singlePosterior (M : OntologicalModel n Ω) (i : Fin n)
    (a : Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑ s : Labeling n, if s i = a then M.posterior s ω else 0

def OntologicalModel.pairPosterior (M : OntologicalModel n Ω) (i j : Fin n)
    (a b : Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑ s : Labeling n, if s i = a ∧ s j = b then M.posterior s ω else 0

/-- Conditional independence for each pair after the other fair labels are averaged out. -/
def OntologicalModel.SatisfiesPUC (M : OntologicalModel n Ω) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ a b : Bool, ∀ᵐ ω ∂M.totalMeasure,
    M.pairPosterior i j a b ω = M.singlePosterior i a ω * M.singlePosterior j b ω

def OntologicalModel.decodingSuccess (M : OntologicalModel n Ω) (guess : Fin n → Ω → Bool) : ℝ :=
  (∑ i : Fin n, ∑ s : Labeling n, (M.prepare s {ω | guess i ω = s i}).toReal) /
    ((n : ℝ) * (2 : ℝ) ^ n)

namespace Proof

/-! ### Module 1: Finite Hypergraph Ramsey Theorem -/

private lemma hypergraph_ramsey_vec :
    ∀ (k c : ℕ) (r : Fin (c + 1) → ℕ),
      ∃ R : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), R ≤ S.card →
        ∀ (col : Finset α → Fin (c + 1)),
          ∃ (a : Fin (c + 1)) (T : Finset α), T ⊆ S ∧ T.card = r a ∧
            ∀ A ⊆ T, A.card = k → col A = a := by
  intro k
  induction k with
  | zero =>
    intro c r
    refine ⟨Finset.univ.sup r, ?_⟩
    intro α _ S hS col
    let a := col ∅
    have hra : r a ≤ S.card := le_trans (Finset.le_sup (Finset.mem_univ a)) hS
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hra
    refine ⟨a, T, hTS, hTcard, ?_⟩
    intro A _ hA
    rw [Finset.card_eq_zero.mp hA]
  | succ k ihk =>
    intro c r
    have hstep : ∀ (m : ℕ) (r : Fin (c + 1) → ℕ), (∑ a, r a) = m →
        ∃ R : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), R ≤ S.card →
          ∀ (col : Finset α → Fin (c + 1)),
            ∃ (a : Fin (c + 1)) (T : Finset α), T ⊆ S ∧ T.card = r a ∧
              ∀ A ⊆ T, A.card = k + 1 → col A = a := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro r hrm
        by_cases hsmall : ∃ a : Fin (c + 1), r a ≤ k
        · obtain ⟨a, ha⟩ := hsmall
          refine ⟨k, ?_⟩
          intro α _ S hS col
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (le_trans ha hS)
          refine ⟨a, T, hTS, hTcard, ?_⟩
          intro A hAT hA
          have hle := Finset.card_le_card hAT
          omega
        · push Not at hsmall
          have hsub : ∀ b : Fin (c + 1),
              ∃ Rb : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), Rb ≤ S.card →
                ∀ (col : Finset α → Fin (c + 1)),
                  ∃ (a : Fin (c + 1)) (T : Finset α),
                    T ⊆ S ∧ T.card = Function.update r b (r b - 1) a ∧
                      ∀ A ⊆ T, A.card = k + 1 → col A = a := by
            intro b
            have hrb_pos : 1 ≤ r b := by have := hsmall b; omega
            have hsum_upd : ∑ a : Fin (c + 1), Function.update r b (r b - 1) a = m - 1 := by
              have h1 := Finset.add_sum_erase Finset.univ (Function.update r b (r b - 1)) (Finset.mem_univ b)
              have h2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ b)
              have heq : ∑ x ∈ Finset.univ.erase b, Function.update r b (r b - 1) x =
                  ∑ x ∈ Finset.univ.erase b, r x := by
                apply Finset.sum_congr rfl
                intro x hx
                exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
              rw [Function.update_self, heq] at h1
              have hle : r b ≤ m := by
                rw [← hrm]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              omega
            have hlt : m - 1 < m := by
              have hle : r b ≤ m := by
                rw [← hrm]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
              omega
            exact ihm (m - 1) hlt (Function.update r b (r b - 1)) hsum_upd
          choose Rvec hRvec using hsub
          obtain ⟨Rprev, hRprev⟩ := ihk c Rvec
          refine ⟨Rprev + 1, ?_⟩
          intro α _ S hS col
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hxS⟩ := hSne
          let S' := S.erase x
          have hS'card : Rprev ≤ S'.card := by
            rw [Finset.card_erase_of_mem hxS]
            omega
          obtain ⟨b, T', hT'S', hT'card, hT'col⟩ :=
            hRprev S' hS'card (fun B => col (insert x B))
          obtain ⟨a, T, hTT', hTcard, hTcol⟩ := hRvec b T' (le_of_eq hT'card.symm) col
          have hTS' : T ⊆ S' := Finset.Subset.trans hTT' hT'S'
          have hxT : x ∉ T := fun hx => (Finset.mem_erase.mp (hTS' hx)).1 rfl
          by_cases hab : a = b
          · subst hab
            refine ⟨a, insert x T,
              Finset.insert_subset hxS (Finset.Subset.trans hTS' (Finset.erase_subset x S)), ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hxT, hTcard, Function.update_self]
              have := hsmall a
              omega
            · intro A hA hAcard
              by_cases hxA : x ∈ A
              · have hBsub : A.erase x ⊆ T' := by
                  intro y hy
                  have hy1 := Finset.mem_erase.mp hy
                  have hy2 := Finset.mem_insert.mp (hA hy1.2)
                  rcases hy2 with rfl | hyT
                  · exact absurd rfl hy1.1
                  · exact hTT' hyT
                have hBcard : (A.erase x).card = k := by
                  rw [Finset.card_erase_of_mem hxA, hAcard]; omega
                have hcolB := hT'col (A.erase x) hBsub hBcard
                rwa [Finset.insert_erase hxA] at hcolB
              · have hAT : A ⊆ T := by
                  intro y hy
                  rcases Finset.mem_insert.mp (hA hy) with rfl | hyT
                  · exact absurd hy hxA
                  · exact hyT
                exact hTcol A hAT hAcard
          · refine ⟨a, T, Finset.Subset.trans hTS' (Finset.erase_subset x S), ?_, hTcol⟩
            rw [hTcard, Function.update_of_ne hab]
    exact hstep (∑ a, r a) r rfl

private lemma hypergraph_ramsey (k c r : ℕ) :
    ∃ R : ℕ, ∀ {α : Type} [DecidableEq α] (S : Finset α), R ≤ S.card →
      ∀ (col : Finset α → Fin (c + 1)),
        ∃ (a : Fin (c + 1)) (T : Finset α), T ⊆ S ∧ T.card = r ∧
          ∀ A ⊆ T, A.card = k → col A = a := by
  obtain ⟨R, hR⟩ := hypergraph_ramsey_vec k c (fun _ => r)
  exact ⟨R, hR⟩

/-! ### Module 2: Discrete Pairwise-Independence + Block-Chebyshev Bound -/

private def marg {n : ℕ} (q : Labeling n → ℝ) (i : Fin n) (a : Bool) : ℝ :=
  ∑ s : Labeling n, if s i = a then q s else 0

private def pairMarg {n : ℕ} (q : Labeling n → ℝ) (i j : Fin n) (a b : Bool) : ℝ :=
  ∑ s : Labeling n, if s i = a ∧ s j = b then q s else 0

private lemma marg_nonneg {n : ℕ} {q : Labeling n → ℝ} (hq0 : ∀ s, 0 ≤ q s)
    (i : Fin n) (a : Bool) : 0 ≤ marg q i a := by
  unfold marg
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hq0 s; exact le_rfl]

private lemma marg_le_one {n : ℕ} {q : Labeling n → ℝ} (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) (i : Fin n) (a : Bool) : marg q i a ≤ 1 := by
  rw [← hq1]
  unfold marg
  exact Finset.sum_le_sum fun s _ => by split_ifs <;> [exact le_rfl; exact hq0 s]

private lemma block_chebyshev {n : ℕ} (q : Labeling n → ℝ)
    (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hpuc : ∀ i j : Fin n, i ≠ j → ∀ a b : Bool,
      pairMarg q i j a b = marg q i a * marg q j b)
    (B : Finset (Fin n)) (a : Bool) (η : ℝ) (hη : 0 < η) (hBne : 0 < B.card)
    (hB : ∀ i ∈ B, η ≤ marg q i a) :
    ∑ s ∈ Finset.univ.filter (fun s : Labeling n => ∀ i ∈ B, s i ≠ a), q s ≤
      1 / ((B.card : ℝ) * η) := by
  let μ : ℝ := ∑ i ∈ B, marg q i a
  have hμ_ge : (B.card : ℝ) * η ≤ μ := by
    calc (B.card : ℝ) * η = ∑ _i ∈ B, η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, marg q i a := Finset.sum_le_sum fun i hi => hB i hi
  have hBpos : (0 : ℝ) < (B.card : ℝ) * η := mul_pos (Nat.cast_pos.mpr hBne) hη
  have hμ_pos : 0 < μ := lt_of_lt_of_le hBpos hμ_ge
  let Y : Labeling n → ℝ := fun s => ∑ i ∈ B, if s i = a then (1 : ℝ) else 0
  have hEY : ∑ s : Labeling n, q s * Y s = μ := by
    simp only [Y, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold marg
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  have hEY2 : ∑ s : Labeling n, q s * (Y s) ^ 2 =
      (∑ i ∈ B, marg q i a * (1 - marg q i a)) + μ ^ 2 := by
    have hsq : ∀ s : Labeling n, q s * (Y s) ^ 2 =
        ∑ i ∈ B, ∑ j ∈ B, (if s i = a ∧ s j = a then q s else 0) := by
      intro s
      rw [sq]
      simp only [Y, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hcomm : ∑ i ∈ B, ∑ s : Labeling n, ∑ j ∈ B, (if s i = a ∧ s j = a then q s else 0) =
        ∑ i ∈ B, ∑ j ∈ B, pairMarg q i j a a := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      rfl
    rw [hcomm]
    have hsplit : ∀ i ∈ B, ∑ j ∈ B, pairMarg q i j a a =
        marg q i a * (1 - marg q i a) + marg q i a * μ := by
      intro i hi
      rw [← Finset.add_sum_erase B (fun j => pairMarg q i j a a) hi]
      have hdiag : pairMarg q i i a a = marg q i a := by
        unfold pairMarg marg
        apply Finset.sum_congr rfl
        intro s _
        simp
      have hoff : ∑ j ∈ B.erase i, pairMarg q i j a a =
          ∑ j ∈ B.erase i, marg q i a * marg q j a := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hpuc i j (Finset.ne_of_mem_erase hj).symm a a
      rw [hdiag, hoff]
      have hμi : μ = marg q i a + ∑ j ∈ B.erase i, marg q j a :=
        (Finset.add_sum_erase B (fun j => marg q j a) hi).symm
      rw [hμi, ← Finset.mul_sum]
      ring
    calc ∑ i ∈ B, ∑ j ∈ B, pairMarg q i j a a
        = ∑ i ∈ B, (marg q i a * (1 - marg q i a) + marg q i a * μ) :=
          Finset.sum_congr rfl hsplit
      _ = (∑ i ∈ B, marg q i a * (1 - marg q i a)) + ∑ i ∈ B, marg q i a * μ :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ B, marg q i a * (1 - marg q i a)) + μ ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hVar : ∑ s : Labeling n, q s * (Y s - μ) ^ 2 ≤ μ := by
    have hexp : ∑ s : Labeling n, q s * (Y s - μ) ^ 2 =
        (∑ s, q s * (Y s) ^ 2) - 2 * μ * (∑ s, q s * Y s) + μ ^ 2 * (∑ s, q s) := by
      have hterm : ∀ s : Labeling n,
          q s * (Y s - μ) ^ 2 = q s * (Y s) ^ 2 - 2 * μ * (q s * Y s) + μ ^ 2 * q s := by
        intro s; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hEY2, hEY, hq1]
    have hsimp : (∑ i ∈ B, marg q i a * (1 - marg q i a)) + μ ^ 2 - 2 * μ * μ + μ ^ 2 * 1 =
        ∑ i ∈ B, marg q i a * (1 - marg q i a) := by ring
    rw [hsimp]
    apply Finset.sum_le_sum
    intro i _
    have h0 := marg_nonneg hq0 i a
    have h1 := marg_le_one hq0 hq1 i a
    nlinarith
  let Z := Finset.univ.filter (fun s : Labeling n => ∀ i ∈ B, s i ≠ a)
  have hZ_le : μ ^ 2 * ∑ s ∈ Z, q s ≤ ∑ s : Labeling n, q s * (Y s - μ) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ s ∈ Z, μ ^ 2 * q s
        = ∑ s ∈ Z, q s * (Y s - μ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro s hs
          have hs' : ∀ i ∈ B, s i ≠ a := (Finset.mem_filter.mp hs).2
          have hYs : Y s = 0 := by
            unfold Y
            apply Finset.sum_eq_zero
            intro i hi
            simp [hs' i hi]
          rw [hYs]; ring
      _ ≤ ∑ s : Labeling n, q s * (Y s - μ) ^ 2 := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro s
          exact mul_nonneg (hq0 s) (sq_nonneg _)
  have hZ_bound : ∑ s ∈ Z, q s ≤ 1 / μ := by
    rw [le_div_iff₀ hμ_pos]
    have hle := le_trans hZ_le hVar
    nlinarith
  exact le_trans hZ_bound (one_div_le_one_div_of_le hBpos hμ_ge)

private lemma uncertain_card_lt_ramsey {k : ℕ} (_hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, ∀ {n : ℕ} (q : Labeling n → ℝ),
      (∀ s, 0 ≤ q s) → (∑ s, q s = 1) →
      (∀ i j : Fin n, i ≠ j → ∀ a b : Bool,
        pairMarg q i j a b = marg q i a * marg q j b) →
      (∀ (A : Finset (Fin n)) (hA : A.card = k),
        ∃ pat : Fin k → Bool,
          ∑ s : Labeling n,
            (if ∀ m : Fin k, s ((A.orderEmbOfFin hA) m) = pat m then q s else 0) = 0) →
      (Finset.univ.filter (fun i : Fin n => η ≤ marg q i true ∧ η ≤ marg q i false)).card < R := by
  let L : ℕ := Nat.floor ((k : ℝ) / η) + 1
  have hLpos : 0 < L := Nat.succ_pos _
  have hkL : (k : ℝ) < (L : ℝ) * η := by
    have hlt : (k : ℝ) / η < (L : ℝ) := by
      dsimp [L]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hη).mp hlt
  have hc_pos : 0 < 2 ^ k := by positivity
  obtain ⟨R, hR⟩ := hypergraph_ramsey k (2 ^ k - 1) (k * L)
  refine ⟨R, ?_⟩
  intro n q hq0 hq1 hpuc hprecl
  let U := Finset.univ.filter (fun i : Fin n => η ≤ marg q i true ∧ η ≤ marg q i false)
  by_contra hge
  push Not at hge
  have h2k_eq : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hc_pos
  let ePat : (Fin k → Bool) ≃ Fin (2 ^ k - 1 + 1) :=
    (Fintype.equivFinOfCardEq (by simp [h2k_eq]))
  let col : Finset (Fin n) → Fin (2 ^ k - 1 + 1) := fun A =>
    if hA : A.card = k then ePat (Classical.choose (hprecl A hA)) else ⟨0, Nat.succ_pos _⟩
  obtain ⟨c0, T, hTU, hTcard, hTcol⟩ := hR U hge col
  let pat : Fin k → Bool := ePat.symm c0
  have hTprecl : ∀ (A : Finset (Fin n)) (hA : A.card = k), A ⊆ T →
      ∑ s : Labeling n,
        (if ∀ m : Fin k, s ((A.orderEmbOfFin hA) m) = pat m then q s else 0) = 0 := by
    intro A hA hAT
    have hcolA : col A = c0 := hTcol A hAT hA
    dsimp [col] at hcolA
    simp only [hA, ↓reduceDIte] at hcolA
    have hpat_eq : Classical.choose (hprecl A hA) = pat := by
      apply ePat.injective
      simpa [pat] using hcolA
    rw [← hpat_eq]
    exact Classical.choose_spec (hprecl A hA)
  let eT : Fin (k * L) ↪o Fin n := T.orderEmbOfFin hTcard
  let blockFun (j : Fin k) (t : Fin L) : Fin n :=
    eT ⟨j.1 * L + t.1, by
      have hj : j.1 + 1 ≤ k := j.2
      have ht : t.1 < L := t.2
      calc j.1 * L + t.1 < j.1 * L + L := Nat.add_lt_add_left ht _
        _ = (j.1 + 1) * L := by ring
        _ ≤ k * L := Nat.mul_le_mul_right L hj⟩
  have hblockFun_inj : ∀ j : Fin k, Function.Injective (blockFun j) := by
    intro j t1 t2 h
    have h1 := eT.injective h
    have h2 : j.1 * L + t1.1 = j.1 * L + t2.1 := congrArg Fin.val h1
    exact Fin.ext (Nat.add_left_cancel h2)
  let block (j : Fin k) : Finset (Fin n) := Finset.univ.image (blockFun j)
  have hblock_card : ∀ j : Fin k, (block j).card = L := by
    intro j
    rw [Finset.card_image_of_injective _ (hblockFun_inj j), Finset.card_fin]
  have hblock_sub : ∀ j : Fin k, block j ⊆ T := by
    intro j i hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.orderEmbOfFin_mem T hTcard _
  have hq_zero_of_hits : ∀ s : Labeling n,
      (∀ j : Fin k, ∃ i ∈ block j, s i = pat j) → q s = 0 := by
    intro s hhits
    have hchoose : ∀ j : Fin k, ∃ t : Fin L, s (blockFun j t) = pat j := by
      intro j
      obtain ⟨i, hi, hsi⟩ := hhits j
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨t, hsi⟩
    choose f hf using hchoose
    let gFun : Fin k → Fin n := fun j => blockFun j (f j)
    have hgMono : StrictMono gFun := by
      intro j1 j2 hj
      apply eT.strictMono
      change j1.1 * L + (f j1).1 < j2.1 * L + (f j2).1
      have h1 : j1.1 + 1 ≤ j2.1 := hj
      have h2 : (f j1).1 < L := (f j1).2
      calc j1.1 * L + (f j1).1 < j1.1 * L + L := Nat.add_lt_add_left h2 _
        _ = (j1.1 + 1) * L := by ring
        _ ≤ j2.1 * L := Nat.mul_le_mul_right L h1
        _ ≤ j2.1 * L + (f j2).1 := Nat.le_add_right _ _
    let gEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono gFun hgMono
    let A : Finset (Fin n) := Finset.univ.image gFun
    have hAcard : A.card = k := by
      rw [Finset.card_image_of_injective _ hgMono.injective, Finset.card_fin]
    have hAT : A ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.orderEmbOfFin_mem T hTcard _
    have hAemb : ∀ m : Fin k, A.orderEmbOfFin hAcard m = gFun m := by
      have h := (Finset.orderEmbOfFin_unique hAcard
        (fun m => Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩) hgMono).symm
      intro m
      exact congrFun h m
    have hsum0 := hTprecl A hAcard hAT
    simp_rw [hAemb] at hsum0
    have hle : q s ≤ ∑ s' : Labeling n,
        (if ∀ m : Fin k, s' (gFun m) = pat m then q s' else 0) := by
      have hterm : q s = (if ∀ m : Fin k, s (gFun m) = pat m then q s else 0) := by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun s' => if ∀ m : Fin k, s' (gFun m) = pat m then q s' else 0)
        (fun s' _ => by split_ifs <;> [exact hq0 s'; exact le_rfl])
        (Finset.mem_univ s)
    linarith [hq0 s]
  let Z (j : Fin k) : Finset (Labeling n) :=
    Finset.univ.filter (fun s : Labeling n => ∀ i ∈ block j, s i ≠ pat j)
  have hZ_bound : ∀ j : Fin k, ∑ s ∈ Z j, q s ≤ 1 / ((L : ℝ) * η) := by
    intro j
    have hb := block_chebyshev q hq0 hq1 hpuc (block j) (pat j) η hη
      (by rw [hblock_card j]; exact hLpos)
      (fun i hi => by
        have hiU : i ∈ U := hTU (hblock_sub j hi)
        have hcond := (Finset.mem_filter.mp hiU).2
        cases pat j
        · exact hcond.2
        · exact hcond.1)
    rwa [hblock_card j] at hb
  have h1_le : (1 : ℝ) ≤ ∑ j : Fin k, ∑ s ∈ Z j, q s := by
    rw [← hq1]
    have hsub : ∀ s : Labeling n,
        q s ≤ ∑ j : Fin k, (if s ∈ Z j then q s else 0) := by
      intro s
      by_cases hex : ∃ j : Fin k, s ∈ Z j
      · obtain ⟨j0, hj0⟩ := hex
        calc q s = (if s ∈ Z j0 then q s else 0) := by simp only [hj0, ↓reduceIte]
          _ ≤ ∑ j : Fin k, (if s ∈ Z j then q s else 0) :=
            Finset.single_le_sum
              (f := fun j => if s ∈ Z j then q s else 0)
              (fun j _ => by split_ifs <;> [exact hq0 s; exact le_rfl])
              (Finset.mem_univ j0)
      · push Not at hex
        have hhits : ∀ j : Fin k, ∃ i ∈ block j, s i = pat j := by
          intro j
          have hnotZ := hex j
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotZ
          obtain ⟨i, hi, hsi⟩ := hnotZ
          exact ⟨i, hi, hsi⟩
        rw [hq_zero_of_hits s hhits]
        exact Finset.sum_nonneg fun j _ => by split_ifs <;> exact le_rfl
    calc ∑ s : Labeling n, q s
        ≤ ∑ s : Labeling n, ∑ j : Fin k, (if s ∈ Z j then q s else 0) :=
          Finset.sum_le_sum fun s _ => hsub s
      _ = ∑ j : Fin k, ∑ s : Labeling n, (if s ∈ Z j then q s else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin k, ∑ s ∈ Z j, q s := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_filter]
          simp
  have hsum_le : ∑ j : Fin k, ∑ s ∈ Z j, q s ≤ (k : ℝ) / ((L : ℝ) * η) := by
    calc ∑ j : Fin k, ∑ s ∈ Z j, q s
        ≤ ∑ _j : Fin k, (1 / ((L : ℝ) * η)) := Finset.sum_le_sum fun j _ => hZ_bound j
      _ = (k : ℝ) * (1 / ((L : ℝ) * η)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (k : ℝ) / ((L : ℝ) * η) := by ring
  have hlt1 : (k : ℝ) / ((L : ℝ) * η) < 1 :=
    (div_lt_one (mul_pos (Nat.cast_pos.mpr hLpos) hη)).mpr hkL
  linarith

/-! ### Module 3: Quantum PBR k-Copy Antidistinguishing POVM & Lifting -/

private lemma sum_bool_prod {k : ℕ} (f : Fin k → Bool → ℂ) :
    ∑ y : Fin k → Bool, ∏ m : Fin k, f m (y m) = ∏ m : Fin k, (f m false + f m true) := by
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro m _
  rw [Fintype.sum_bool, add_comm]

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma conj_mul_self_eq_normSq (z : ℂ) :
    (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private def splitBasis {d n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) :
    ProductBasis d n ≃ ProductBasis d k × ({i : Fin n // i ∉ A} → Fin d) where
  toFun v := (fun m => v (A.orderEmbOfFin hA m), fun j => v j.1)
  invFun p i :=
    if hi : i ∈ A then p.1 ((A.orderIsoOfFin hA).symm ⟨i, hi⟩)
    else p.2 ⟨i, hi⟩
  left_inv v := by
    funext i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceDIte]
      have hval : A.orderEmbOfFin hA ((A.orderIsoOfFin hA).symm ⟨i, hi⟩) = i := by
        have h1 := (A.orderIsoOfFin hA).apply_symm_apply ⟨i, hi⟩
        exact congrArg Subtype.val h1
      rw [hval]
    · simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext m
      have hm : A.orderEmbOfFin hA m ∈ A := Finset.orderEmbOfFin_mem A hA m
      simp only [hm, ↓reduceDIte]
      have hsymm : (A.orderIsoOfFin hA).symm ⟨A.orderEmbOfFin hA m, hm⟩ = m := by
        apply (A.orderIsoOfFin hA).injective
        rw [(A.orderIsoOfFin hA).apply_symm_apply]
        rfl
      rw [hsymm]
    · funext j
      simp [j.2]

private def liftMat {d n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k)
    (B : Matrix (ProductBasis d k) (ProductBasis d k) ℂ) :
    Matrix (ProductBasis d n) (ProductBasis d n) ℂ :=
  fun v w =>
    if ∀ i : Fin n, i ∉ A → v i = w i then
      B (fun m => v (A.orderEmbOfFin hA m)) (fun m => w (A.orderEmbOfFin hA m))
    else 0

private lemma liftMat_conjTranspose {d n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k)
    (B : Matrix (ProductBasis d k) (ProductBasis d k) ℂ) :
    (liftMat A hA B)ᴴ = liftMat A hA Bᴴ := by
  ext v w
  simp only [Matrix.conjTranspose_apply, liftMat]
  by_cases h1 : ∀ i : Fin n, i ∉ A → w i = v i
  · have h2 : ∀ i : Fin n, i ∉ A → v i = w i := fun i hi => (h1 i hi).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  · have h2 : ¬ ∀ i : Fin n, i ∉ A → v i = w i := fun hv => h1 fun i hi => (hv i hi).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), star_zero]

private lemma liftMat_one {d n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k) :
    liftMat A hA (1 : Matrix (ProductBasis d k) (ProductBasis d k) ℂ) = 1 := by
  ext v w
  simp only [liftMat, Matrix.one_apply]
  by_cases hvw : v = w
  · subst hvw; simp
  · simp only [hvw, ↓reduceIte]
    split_ifs with hAc hEq
    · exfalso
      apply hvw
      funext i
      by_cases hi : i ∈ A
      · let m := (A.orderIsoOfFin hA).symm ⟨i, hi⟩
        have hm : A.orderEmbOfFin hA m = i :=
          congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨i, hi⟩)
        have h1 := congrFun hEq m
        rwa [hm] at h1
      · exact hAc i hi
    · rfl
    · rfl

private lemma liftMat_sum {d n k : ℕ} {ι : Type*} (s : Finset ι)
    (A : Finset (Fin n)) (hA : A.card = k)
    (B : ι → Matrix (ProductBasis d k) (ProductBasis d k) ℂ) :
    ∑ j ∈ s, liftMat A hA (B j) = liftMat A hA (∑ j ∈ s, B j) := by
  ext v w
  simp only [Matrix.sum_apply, liftMat]
  split_ifs <;> simp

private lemma liftMat_mul {d n k : ℕ} (A : Finset (Fin n)) (hA : A.card = k)
    (B₁ B₂ : Matrix (ProductBasis d k) (ProductBasis d k) ℂ) :
    liftMat A hA (B₁ * B₂) = liftMat A hA B₁ * liftMat A hA B₂ := by
  ext v w
  simp only [liftMat, Matrix.mul_apply]
  split_ifs with hAc
  · let e := splitBasis (d := d) A hA
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    let yv : {i : Fin n // i ∉ A} → Fin d := fun j => v j.1
    have hinner : ∀ x : ProductBasis d k,
        ∑ y : {i : Fin n // i ∉ A} → Fin d,
          (if ∀ i, i ∉ A → v i = e.symm (x, y) i then
            B₁ (fun m => v (A.orderEmbOfFin hA m)) (fun m => e.symm (x, y) (A.orderEmbOfFin hA m))
          else 0) *
          (if ∀ i, i ∉ A → e.symm (x, y) i = w i then
            B₂ (fun m => e.symm (x, y) (A.orderEmbOfFin hA m)) (fun m => w (A.orderEmbOfFin hA m))
          else 0) =
        B₁ (fun m => v (A.orderEmbOfFin hA m)) x * B₂ x (fun m => w (A.orderEmbOfFin hA m)) := by
      intro x
      have hx : (fun m => e.symm (x, yv) (A.orderEmbOfFin hA m)) = x := by
        funext m
        exact congrFun (congrArg Prod.fst (e.apply_symm_apply (x, yv))) m
      rw [Finset.sum_eq_single yv]
      · have h1 : ∀ i, i ∉ A → v i = e.symm (x, yv) i := fun i hi => by
          change v i = (if h : i ∈ A then _ else yv ⟨i, h⟩)
          simp [hi, yv]
        have h2 : ∀ i, i ∉ A → e.symm (x, yv) i = w i := fun i hi => by
          rw [← h1 i hi]; exact hAc i hi
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), hx]
      · intro y _ hy
        have hne : ¬ (∀ i, i ∉ A → v i = e.symm (x, y) i) := by
          intro hall
          apply hy
          funext j
          have := hall j.1 j.2
          change v j.1 = (if h : j.1 ∈ A then _ else y ⟨j.1, h⟩) at this
          simp only [j.2, ↓reduceDIte] at this
          exact this.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
  · symm
    apply Finset.sum_eq_zero
    intro u _
    push Not at hAc
    obtain ⟨i0, hi0, hne⟩ := hAc
    by_cases h1 : ∀ i, i ∉ A → v i = u i
    · have h2 : ¬ ∀ i, i ∉ A → u i = w i := fun hw => hne ((h1 i0 hi0).trans (hw i0 hi0))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

private lemma productState_split {d n k : ℕ} (ψ φ : Fin d → ℂ) (s : Labeling n)
    (A : Finset (Fin n)) (hA : A.card = k)
    (x : ProductBasis d k) (y : {i : Fin n // i ∉ A} → Fin d) :
    productState ψ φ s ((splitBasis A hA).symm (x, y)) =
      productState ψ φ (fun m => s (A.orderEmbOfFin hA m)) x *
        ∏ j : {i : Fin n // i ∉ A}, if s j.1 then φ (y j) else ψ (y j) := by
  unfold productState
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · let eA := A.orderIsoOfFin hA
    rw [← Finset.prod_attach A]
    refine (Fintype.prod_equiv eA _ _ ?_).symm
    intro m
    have hval : (splitBasis A hA).symm (x, y) (eA m).1 = x m := by
      have h1 := congrFun (congrArg Prod.fst ((splitBasis A hA).apply_symm_apply (x, y))) m
      exact h1
    change (if s (eA m).1 = true then φ (x m) else ψ (x m)) =
      if s (eA m).1 = true then φ ((splitBasis A hA).symm (x, y) (eA m).1)
      else ψ ((splitBasis A hA).symm (x, y) (eA m).1)
    rw [hval]
  · rw [← Finset.prod_attach Aᶜ]
    let eC : {i : Fin n // i ∉ A} ≃ {i : Fin n // i ∈ Aᶜ} :=
      { toFun := fun j => ⟨j.1, Finset.mem_compl.mpr j.2⟩
        invFun := fun j => ⟨j.1, Finset.mem_compl.mp j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Fintype.prod_equiv eC _ _ ?_).symm
    intro j
    have hval : (splitBasis A hA).symm (x, y) j.1 = y j := by
      simp [splitBasis, j.2]
    change (if s j.1 = true then φ (y j) else ψ (y j)) =
      if s j.1 = true then φ ((splitBasis A hA).symm (x, y) j.1)
      else ψ ((splitBasis A hA).symm (x, y) j.1)
    rw [hval]

private lemma dotProduct_liftMat_productState {d n k : ℕ} {ψ φ : Fin d → ℂ}
    (hψ : IsUnitVector ψ) (hφ : IsUnitVector φ)
    (A : Finset (Fin n)) (hA : A.card = k)
    (B : Matrix (ProductBasis d k) (ProductBasis d k) ℂ) (s : Labeling n) :
    dotProduct (star (productState ψ φ s)) ((liftMat A hA B).mulVec (productState ψ φ s)) =
      dotProduct (star (productState ψ φ (fun m => s (A.orderEmbOfFin hA m))))
        (B.mulVec (productState ψ φ (fun m => s (A.orderEmbOfFin hA m)))) := by
  let e := splitBasis (d := d) A hA
  let sA : Labeling k := fun m => s (A.orderEmbOfFin hA m)
  let cRest : ({i : Fin n // i ∉ A} → Fin d) → ℂ :=
    fun y => ∏ j : {i : Fin n // i ∉ A}, if s j.1 then φ (y j) else ψ (y j)
  have hnorm_rest : ∑ y : {i : Fin n // i ∉ A} → Fin d, star (cRest y) * cRest y = 1 := by
    have hterm : ∀ y, star (cRest y) * cRest y =
        ∏ j : {i : Fin n // i ∉ A}, ((Complex.normSq (if s j.1 then φ (y j) else ψ (y j)) : ℝ) : ℂ) := by
      intro y
      simp only [cRest, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      exact star_mul_self_eq_normSq _
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : {i : Fin n // i ∉ A}) (a : Fin d) =>
      ((Complex.normSq (if s j.1 then φ a else ψ a) : ℝ) : ℂ))]
    apply Finset.prod_eq_one
    intro j _
    norm_cast
    cases s j.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hψ
    · simp only [↓reduceIte]; exact hφ
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ x : ProductBasis d k,
      ∑ y : {i : Fin n // i ∉ A} → Fin d,
        star (productState ψ φ s (e.symm (x, y))) *
          ∑ w : ProductBasis d n, liftMat A hA B (e.symm (x, y)) w * productState ψ φ s w =
      star (productState ψ φ sA x) * ∑ x' : ProductBasis d k, B x x' * productState ψ φ sA x' := by
    intro x
    have hmid : ∀ y : {i : Fin n // i ∉ A} → Fin d,
        ∑ w : ProductBasis d n, liftMat A hA B (e.symm (x, y)) w * productState ψ φ s w =
        cRest y * ∑ x' : ProductBasis d k, B x x' * productState ψ φ sA x' := by
      intro y
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hstep : ∀ x' : ProductBasis d k,
          ∑ y' : {i : Fin n // i ∉ A} → Fin d,
            liftMat A hA B (e.symm (x, y)) (e.symm (x', y')) * productState ψ φ s (e.symm (x', y')) =
          cRest y * (B x x' * productState ψ φ sA x') := by
        intro x'
        rw [Finset.sum_eq_single y]
        · have hx : (fun m => e.symm (x, y) (A.orderEmbOfFin hA m)) = x := by
            funext m; exact congrFun (congrArg Prod.fst (e.apply_symm_apply (x, y))) m
          have hx' : (fun m => e.symm (x', y) (A.orderEmbOfFin hA m)) = x' := by
            funext m; exact congrFun (congrArg Prod.fst (e.apply_symm_apply (x', y))) m
          have hAc : ∀ i, i ∉ A → e.symm (x, y) i = e.symm (x', y) i := fun i hi => by
            simp [e, splitBasis, hi]
          have hl : liftMat A hA B (e.symm (x, y)) (e.symm (x', y)) = B x x' := by
            change (if ∀ i, i ∉ A → e.symm (x, y) i = e.symm (x', y) i then
              B (fun m => e.symm (x, y) (A.orderEmbOfFin hA m))
                (fun m => e.symm (x', y) (A.orderEmbOfFin hA m))
              else 0) = B x x'
            rw [ite_eq_left_of_eq_true _ _ (eq_true hAc), hx, hx']
          rw [hl]
          dsimp only [e]
          rw [productState_split]
          ring
        · intro y' _ hy'
          have hAc : ¬ ∀ i, i ∉ A → e.symm (x, y) i = e.symm (x', y') i := by
            intro hall
            apply hy'
            funext j
            have := hall j.1 j.2
            simp only [e, splitBasis, Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte] at this
            exact this.symm
          have hl : liftMat A hA B (e.symm (x, y)) (e.symm (x', y')) = 0 := by
            change (if ∀ i, i ∉ A → e.symm (x, y) i = e.symm (x', y') i then _ else 0) = 0
            rw [ite_eq_right_of_eq_false _ _ (eq_false hAc)]
          rw [hl, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hstep, ← Finset.mul_sum]
    simp_rw [hmid]
    have hfactor : ∀ y : {i : Fin n // i ∉ A} → Fin d,
        star (productState ψ φ s (e.symm (x, y))) *
          (cRest y * ∑ x', B x x' * productState ψ φ sA x') =
        (star (cRest y) * cRest y) *
          (star (productState ψ φ sA x) * ∑ x', B x x' * productState ψ φ sA x') := by
      intro y
      dsimp only [e]
      rw [productState_split, star_mul]
      ring
    simp_rw [hfactor, ← Finset.sum_mul, hnorm_rest, one_mul]
  simp_rw [hinner]
  rfl

private lemma bornProbability_phase_invariant {d n m : ℕ} (E : POVM d n m)
    (ψ φ : Fin d → ℂ) (ζ : ℂ) (hζ : Complex.normSq ζ = 1) (s : Labeling n) (j : Fin m) :
    bornProbability E (productState ψ (fun a => ζ * φ a) s) j =
      bornProbability E (productState ψ φ s) j := by
  let c : ℂ := ∏ i : Fin n, if s i then ζ else 1
  have hc : star c * c = 1 := by
    simp only [c, star_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases s i
    · simp
    · simp only [↓reduceIte]; rw [star_mul_self_eq_normSq, hζ]; norm_cast
  have hv : productState ψ (fun a => ζ * φ a) s = fun v => c * productState ψ φ s v := by
    funext v
    simp only [productState, c, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> simp
  unfold bornProbability
  rw [hv]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul]
  calc ∑ v, (star (productState ψ φ s v) * star c) * ∑ w, E.effect j v w * (c * productState ψ φ s w)
      = (star c * c) * ∑ v, star (productState ψ φ s v) * ∑ w, E.effect j v w * productState ψ φ s w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
    _ = ∑ v, star (productState ψ φ s v) * ∑ w, E.effect j v w * productState ψ φ s w := by
        rw [hc, one_mul]

private lemma exists_pbr_params {d : ℕ} (ψ φ : Fin d → ℂ)
    (hψ : IsUnitVector ψ) (hφ : IsUnitVector φ)
    (hlo : (1 / 2 : ℝ) < squaredOverlap ψ φ) (hhi : squaredOverlap ψ φ < 1) :
    ∃ (ζ : ℂ) (c0 s0 : ℝ) (u0 u1 : Fin d → ℂ) (k : ℕ) (z g : ℂ),
      Complex.normSq ζ = 1 ∧
      c0 ^ 2 + s0 ^ 2 = 1 ∧
      (∀ a, ψ a = (c0 : ℂ) * u0 a + (s0 : ℂ) * u1 a) ∧
      (∀ a, ζ * φ a = (c0 : ℂ) * u0 a - (s0 : ℂ) * u1 a) ∧
      (∀ b1 b2 : Bool,
        ∑ a : Fin d, star ((if b1 then u1 else u0) a) * (if b2 then u1 else u0) a =
          if b1 = b2 then 1 else 0) ∧
      1 ≤ k ∧
      Complex.normSq z = 1 ∧
      Complex.normSq g = 1 ∧
      ((c0 : ℂ) + z * (s0 : ℂ)) ^ k = (c0 : ℂ) ^ k * (g + 1) := by
  let c : ℂ := ∑ a : Fin d, star (ψ a) * φ a
  have hc_sq : Complex.normSq c = squaredOverlap ψ φ := rfl
  let r : ℝ := Real.sqrt (squaredOverlap ψ φ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = squaredOverlap ψ φ := Real.sq_sqrt (by linarith)
  have hr_lt1 : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by rw [hr_sq]; linarith
    nlinarith [hr_pos]
  let ζ : ℂ := star c / (r : ℂ)
  have hζ_norm : Complex.normSq ζ = 1 := by
    simp only [ζ, Complex.star_def, map_div₀, Complex.normSq_conj, Complex.normSq_ofReal]
    rw [hc_sq, ← hr_sq, sq]
    field_simp [hr_pos.ne']
  let φ' : Fin d → ℂ := fun a => ζ * φ a
  have hφ' : IsUnitVector φ' := by
    unfold IsUnitVector
    simp only [φ', map_mul, hζ_norm, one_mul]
    exact hφ
  have hψφ' : ∑ a : Fin d, star (ψ a) * φ' a = (r : ℂ) := by
    have h1 : ∑ a : Fin d, star (ψ a) * φ' a = ζ * c := by
      dsimp only [c, φ']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [h1]
    dsimp [ζ]
    rw [div_mul_eq_mul_div, conj_mul_self_eq_normSq, hc_sq, ← hr_sq]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast
    field_simp [hrC]
  have hφ'ψ : ∑ a : Fin d, star (φ' a) * ψ a = (r : ℂ) := by
    have h1 : ∑ a : Fin d, star (φ' a) * ψ a = star (∑ a : Fin d, star (ψ a) * φ' a) := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_comm]
    rw [h1, hψφ', Complex.star_def, Complex.conj_ofReal]
  let c0 : ℝ := Real.sqrt ((1 + r) / 2)
  let s0 : ℝ := Real.sqrt ((1 - r) / 2)
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr (by linarith)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by linarith)
  have hc0_sq : c0 ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hs0_sq : s0 ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hc0s0 : c0 ^ 2 + s0 ^ 2 = 1 := by linarith
  let u0 : Fin d → ℂ := fun a => ((1 / (2 * c0) : ℝ) : ℂ) * (ψ a + φ' a)
  let u1 : Fin d → ℂ := fun a => ((1 / (2 * s0) : ℝ) : ℂ) * (ψ a - φ' a)
  have hψ_exp : ∀ a, ψ a = (c0 : ℂ) * u0 a + (s0 : ℂ) * u1 a := by
    intro a
    dsimp [u0, u1]
    have hc0C : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0_pos.ne'
    have hs0C : (s0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0_pos.ne'
    push_cast
    field_simp [hc0C, hs0C]
    ring
  have hφ'_exp : ∀ a, φ' a = (c0 : ℂ) * u0 a - (s0 : ℂ) * u1 a := by
    intro a
    dsimp [u0, u1]
    have hc0C : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0_pos.ne'
    have hs0C : (s0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0_pos.ne'
    push_cast
    field_simp [hc0C, hs0C]
    ring
  have hψ_norm : ∑ a : Fin d, star (ψ a) * ψ a = 1 := by
    simp_rw [star_mul_self_eq_normSq]
    exact_mod_cast hψ
  have hφ'_norm : ∑ a : Fin d, star (φ' a) * φ' a = 1 := by
    simp_rw [star_mul_self_eq_normSq]
    exact_mod_cast hφ'
  have hu_ortho : ∀ b1 b2 : Bool,
      ∑ a : Fin d, star ((if b1 then u1 else u0) a) * (if b2 then u1 else u0) a =
        if b1 = b2 then 1 else 0 := by
    have hu00 : ∑ a : Fin d, star (u0 a) * u0 a = 1 := by
      have hexp : ∀ a, star (u0 a) * u0 a =
          ((1 / (4 * c0 ^ 2) : ℝ) : ℂ) *
            (star (ψ a) * ψ a + star (ψ a) * φ' a + star (φ' a) * ψ a + star (φ' a) * φ' a) := by
        intro a
        dsimp [u0]
        simp only [map_mul, map_add, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hexp, ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      rw [hψ_norm, hψφ', hφ'ψ, hφ'_norm]
      have hsqC : (c0 : ℂ) ^ 2 = ((1 + r) / 2 : ℝ) := by exact_mod_cast hc0_sq
      push_cast
      rw [hsqC]
      push_cast
      have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by
        exact_mod_cast (show (1 + r : ℝ) ≠ 0 by linarith)
      field_simp [h1r]
      ring
    have hu11 : ∑ a : Fin d, star (u1 a) * u1 a = 1 := by
      have hexp : ∀ a, star (u1 a) * u1 a =
          ((1 / (4 * s0 ^ 2) : ℝ) : ℂ) *
            (star (ψ a) * ψ a - star (ψ a) * φ' a - star (φ' a) * ψ a + star (φ' a) * φ' a) := by
        intro a
        dsimp [u1]
        simp only [map_mul, map_sub, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hexp, ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hψ_norm, hψφ', hφ'ψ, hφ'_norm]
      have hsqC : (s0 : ℂ) ^ 2 = ((1 - r) / 2 : ℝ) := by exact_mod_cast hs0_sq
      push_cast
      rw [hsqC]
      push_cast
      have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        exact_mod_cast (show (1 - r : ℝ) ≠ 0 by linarith)
      field_simp [h1r]
      ring
    have hu01 : ∑ a : Fin d, star (u0 a) * u1 a = 0 := by
      have hexp : ∀ a, star (u0 a) * u1 a =
          ((1 / (4 * c0 * s0) : ℝ) : ℂ) *
            (star (ψ a) * ψ a - star (ψ a) * φ' a + star (φ' a) * ψ a - star (φ' a) * φ' a) := by
        intro a
        dsimp [u0, u1]
        simp only [map_mul, map_add, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hexp, ← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hψ_norm, hψφ', hφ'ψ, hφ'_norm]
      ring
    have hu10 : ∑ a : Fin d, star (u1 a) * u0 a = 0 := by
      have h1 : ∑ a : Fin d, star (u1 a) * u0 a = star (∑ a : Fin d, star (u0 a) * u1 a) := by
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp [mul_comm]
      rw [h1, hu01, star_zero]
    intro b1 b2
    cases b1 <;> cases b2
    · exact hu00
    · exact hu01
    · exact hu10
    · exact hu11
  let t : ℝ := s0 / c0
  have ht_pos : 0 < t := div_pos hs0_pos hc0_pos
  have ht_lt1 : t < 1 := by
    rw [div_lt_one hc0_pos]
    have : s0 ^ 2 < c0 ^ 2 := by linarith
    nlinarith [hs0_pos, hc0_pos]
  obtain ⟨k, hk2⟩ : ∃ k : ℕ, (2 : ℝ) ≤ (1 + t) ^ k := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 + t)⁻¹ < 1 by rw [inv_lt_one_iff₀]; right; linarith)
    refine ⟨k, ?_⟩
    rw [inv_pow] at hk
    have hpos : (0 : ℝ) < (1 + t) ^ k := by positivity
    have := (inv_lt_comm₀ hpos (by norm_num)).mp hk
    linarith
  have hk_ge1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk2
    linarith
  let fIVT : ℝ → ℝ := fun θ => ‖((1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k - 1‖
  have hf_cont : ContinuousOn fIVT (Set.Icc 0 Real.pi) := by
    apply Continuous.continuousOn
    fun_prop
  have hf0 : 1 ≤ fIVT 0 := by
    dsimp [fIVT]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    have hval : ((1 : ℂ) + (t : ℂ)) ^ k - 1 = (((1 + t) ^ k - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hfpi : fIVT Real.pi ≤ 1 := by
    dsimp [fIVT]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexp]
    have hval : ((1 : ℂ) + (t : ℂ) * (-1)) ^ k - 1 = (((1 - t) ^ k - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hval, Complex.norm_real]
    have h1t_pos : 0 < 1 - t := by linarith
    have h1t_lt1 : 1 - t < 1 := by linarith
    have hpow_pos : 0 < (1 - t) ^ k := pow_pos h1t_pos k
    have hpow_lt1 : (1 - t) ^ k < 1 := pow_lt_one₀ h1t_pos.le h1t_lt1 (by omega)
    rw [Real.norm_of_nonpos (by linarith)]
    linarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hf_cont ⟨hfpi, hf0⟩
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let g : ℂ := ((1 : ℂ) + (t : ℂ) * z) ^ k - 1
  have hz_norm : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have : ‖z‖ = 1 := by
      dsimp [z]
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [this, one_pow]
  have hg_norm : Complex.normSq g = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hgn : ‖g‖ = 1 := hθ
    rw [hgn, one_pow]
  have hgeom : ((c0 : ℂ) + z * (s0 : ℂ)) ^ k = (c0 : ℂ) ^ k * (g + 1) := by
    dsimp only [g, t]
    have hc0C : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0_pos.ne'
    have hfac : (c0 : ℂ) + z * (s0 : ℂ) = (c0 : ℂ) * (1 + ((s0 / c0 : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hc0C]
    rw [hfac, mul_pow]
    ring
  exact ⟨ζ, c0, s0, u0, u1, k, z, g, hζ_norm, hc0s0, hψ_exp, hφ'_exp, hu_ortho, hk_ge1,
    hz_norm, hg_norm, hgeom⟩

private lemma exists_pbr_k_vectors {d k : ℕ} (ψ φ' u0 u1 : Fin d → ℂ)
    (c0 s0 : ℝ) (z g : ℂ)
    (hc0s0 : c0 ^ 2 + s0 ^ 2 = 1)
    (hψ_exp : ∀ a, ψ a = (c0 : ℂ) * u0 a + (s0 : ℂ) * u1 a)
    (hφ'_exp : ∀ a, φ' a = (c0 : ℂ) * u0 a - (s0 : ℂ) * u1 a)
    (hu_ortho : ∀ b1 b2 : Bool,
      ∑ a : Fin d, star ((if b1 then u1 else u0) a) * (if b2 then u1 else u0) a =
        if b1 = b2 then 1 else 0)
    (hz_norm : Complex.normSq z = 1) (hg_norm : Complex.normSq g = 1)
    (hgeom : ((c0 : ℂ) + z * (s0 : ℂ)) ^ k = (c0 : ℂ) ^ k * (g + 1)) :
    ∃ xi : (Fin k → Bool) → ProductBasis d k → ℂ,
      (∀ pat1 pat2 : Fin k → Bool,
        dotProduct (star (xi pat1)) (xi pat2) = if pat1 = pat2 then 1 else 0) ∧
      (∀ pat : Fin k → Bool,
        dotProduct (star (xi pat)) (productState ψ φ' pat) = 0) ∧
      (∀ s : Fin k → Bool,
        ∑ pat : Fin k → Bool,
          star (dotProduct (star (xi pat)) (productState ψ φ' s)) *
            dotProduct (star (xi pat)) (productState ψ φ' s) = 1) := by
  let uB : Bool → Fin d → ℂ := fun b => if b then u1 else u0
  let basisVec : (Fin k → Bool) → ProductBasis d k → ℂ :=
    fun y v => ∏ m : Fin k, uB (y m) (v m)
  have hbasis_ortho : ∀ y1 y2 : Fin k → Bool,
      dotProduct (star (basisVec y1)) (basisVec y2) = if y1 = y2 then 1 else 0 := by
    intro y1 y2
    simp only [dotProduct, Pi.star_apply, basisVec, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (m : Fin k) (a : Fin d) => star (uB (y1 m) a) * uB (y2 m) a)]
    have h1 : ∀ m : Fin k, ∑ a : Fin d, star (uB (y1 m) a) * uB (y2 m) a =
        if y1 m = y2 m then 1 else 0 := fun m => hu_ortho (y1 m) (y2 m)
    simp_rw [h1]
    by_cases hy : y1 = y2
    · subst hy; simp
    · simp only [hy, ↓reduceIte]
      have hex : ∃ m : Fin k, y1 m ≠ y2 m := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨m0, hm0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ m0) (by simp [hm0])
  let invSqrt2k : ℂ := ((1 / Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ)
  have hinvSqrt_sq : star invSqrt2k * invSqrt2k = ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [star_mul_self_eq_normSq]
    dsimp [invSqrt2k]
    rw [Complex.normSq_ofReal]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    congr 1
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt h2pos.le]
  let coeff : (Fin k → Bool) → (Fin k → Bool) → ℂ := fun pat y =>
    invSqrt2k *
      (∏ m : Fin k, if y m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
      (if y = fun _ => false then -star g else 1)
  let xi : (Fin k → Bool) → ProductBasis d k → ℂ :=
    fun pat v => ∑ y : Fin k → Bool, coeff pat y * basisVec y v
  have hcoeff_rows : ∀ pat1 pat2 : Fin k → Bool,
      ∑ y : Fin k → Bool, star (coeff pat1 y) * coeff pat2 y = if pat1 = pat2 then 1 else 0 := by
    intro pat1 pat2
    have hterm : ∀ y : Fin k → Bool,
        star (coeff pat1 y) * coeff pat2 y =
          ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) *
            ∏ m : Fin k, if y m then (if pat1 m = pat2 m then (1 : ℂ) else -1) else 1 := by
      intro y
      dsimp only [coeff]
      have hg1 : star (if y = fun _ => false then -star g else (1 : ℂ)) *
          (if y = fun _ => false then -star g else (1 : ℂ)) = 1 := by
        split_ifs
        · rw [star_neg, star_star, neg_mul_neg, mul_star_self_eq_normSq, hg_norm]; norm_cast
        · simp
      have hprod : star (∏ m : Fin k, if y m then (if pat1 m then (-1 : ℂ) else 1) * star z else 1) *
          (∏ m : Fin k, if y m then (if pat2 m then (-1 : ℂ) else 1) * star z else 1) =
          ∏ m : Fin k, if y m then (if pat1 m = pat2 m then (1 : ℂ) else -1) else 1 := by
        rw [star_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _
        cases y m
        · simp
        · have hzz : z * star z = 1 := by rw [mul_star_self_eq_normSq, hz_norm]; norm_cast
          cases pat1 m <;> cases pat2 m <;>
            (simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, neg_mul,
              mul_neg, star_neg, star_star, neg_neg]; rw [hzz])
      calc star (invSqrt2k * (∏ m, if y m then (if pat1 m then (-1 : ℂ) else 1) * star z else 1) *
              (if y = fun _ => false then -star g else 1)) *
            (invSqrt2k * (∏ m, if y m then (if pat2 m then (-1 : ℂ) else 1) * star z else 1) *
              (if y = fun _ => false then -star g else 1))
          = (star invSqrt2k * invSqrt2k) *
            (star (∏ m, if y m then (if pat1 m then (-1 : ℂ) else 1) * star z else 1) *
              (∏ m, if y m then (if pat2 m then (-1 : ℂ) else 1) * star z else 1)) *
            (star (if y = fun _ => false then -star g else 1) *
              (if y = fun _ => false then -star g else 1)) := by
            simp only [star_mul]; ring
        _ = ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) *
            ∏ m : Fin k, if y m then (if pat1 m = pat2 m then (1 : ℂ) else -1) else 1 := by
            rw [hinvSqrt_sq, hprod, hg1, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_bool_prod (fun m b => if b then (if pat1 m = pat2 m then (1 : ℂ) else -1) else 1)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hp : pat1 = pat2
    · subst hp
      simp only [↓reduceIte, one_add_one_eq_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      have h2ne : ((2 : ℂ) ^ k) ≠ 0 := by positivity
      field_simp [h2ne]
    · simp only [hp, ↓reduceIte]
      have hex : ∃ m : Fin k, pat1 m ≠ pat2 m := by
        by_contra hall; push Not at hall; exact hp (funext hall)
      obtain ⟨m0, hm0⟩ := hex
      have hzero : ∏ m : Fin k, ((1 : ℂ) + if pat1 m = pat2 m then (1 : ℂ) else -1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m0) (by simp only [hm0, ↓reduceIte]; ring)
      rw [hzero, mul_zero]
  have hcoeff_cols : ∀ y1 y2 : Fin k → Bool,
      ∑ pat : Fin k → Bool, coeff pat y1 * star (coeff pat y2) = if y1 = y2 then 1 else 0 := by
    intro y1 y2
    by_cases hy : y1 = y2
    · subst hy
      simp only [↓reduceIte]
      have hterm : ∀ pat : Fin k → Bool, coeff pat y1 * star (coeff pat y1) = ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) := by
        intro pat
        dsimp only [coeff]
        have hg1 : (if y1 = fun _ => false then -star g else (1 : ℂ)) *
            star (if y1 = fun _ => false then -star g else (1 : ℂ)) = 1 := by
          split_ifs
          · rw [star_neg, star_star, neg_mul_neg, star_mul_self_eq_normSq, hg_norm]; norm_cast
          · simp
        have hprod : (∏ m : Fin k, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
            star (∏ m : Fin k, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) = 1 := by
          rw [star_prod, ← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro m _
          cases y1 m
          · simp
          · have hzz : star z * z = 1 := by rw [star_mul_self_eq_normSq, hz_norm]; norm_cast
            cases pat m <;>
              (simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_neg,
                star_neg, star_star, neg_neg]; rw [hzz])
        calc (invSqrt2k * (∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                (if y1 = fun _ => false then -star g else 1)) *
              star (invSqrt2k * (∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                (if y1 = fun _ => false then -star g else 1))
            = (star invSqrt2k * invSqrt2k) *
              ((∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                star (∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1)) *
              ((if y1 = fun _ => false then -star g else 1) *
                star (if y1 = fun _ => false then -star g else 1)) := by
              simp only [star_mul]; ring
          _ = ((1 / (2 : ℝ) ^ k : ℝ) : ℂ) := by rw [hinvSqrt_sq, hprod, hg1, mul_one, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h2ne : ((2 : ℂ) ^ k) ≠ 0 := by positivity
      field_simp [h2ne]
    · simp only [hy, ↓reduceIte]
      let constFactor : ℂ :=
        (star invSqrt2k * invSqrt2k) *
          ((if y1 = fun _ => false then -star g else 1) *
            star (if y2 = fun _ => false then -star g else 1)) *
          (∏ m : Fin k, (if y1 m then star z else 1) * (if y2 m then z else 1))
      have hterm : ∀ pat : Fin k → Bool,
          coeff pat y1 * star (coeff pat y2) =
            constFactor * ∏ m : Fin k, if y1 m ≠ y2 m then (if pat m then (-1 : ℂ) else 1) else 1 := by
        intro pat
        dsimp only [coeff, constFactor]
        have hprod : (∏ m : Fin k, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
            star (∏ m : Fin k, if y2 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) =
            (∏ m : Fin k, (if y1 m then star z else 1) * (if y2 m then z else 1)) *
            (∏ m : Fin k, if y1 m ≠ y2 m then (if pat m then (-1 : ℂ) else 1) else 1) := by
          rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro m _
          cases y1 m <;> cases y2 m <;> cases pat m <;>
            (simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ne_eq,
              not_true_eq_false, not_false_eq_true, star_mul, star_star, star_neg, star_one]; ring)
        calc (invSqrt2k * (∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                (if y1 = fun _ => false then -star g else 1)) *
              star (invSqrt2k * (∏ m, if y2 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                (if y2 = fun _ => false then -star g else 1))
            = (star invSqrt2k * invSqrt2k) *
              ((if y1 = fun _ => false then -star g else 1) *
                star (if y2 = fun _ => false then -star g else 1)) *
              ((∏ m, if y1 m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
                star (∏ m, if y2 m then (if pat m then (-1 : ℂ) else 1) * star z else 1)) := by
              simp only [star_mul]; ring
          _ = constFactor * ∏ m : Fin k, if y1 m ≠ y2 m then (if pat m then (-1 : ℂ) else 1) else 1 := by
              rw [hprod]; dsimp only [constFactor]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_bool_prod (fun m b => if y1 m ≠ y2 m then (if b then (-1 : ℂ) else 1) else 1)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ m : Fin k, y1 m ≠ y2 m := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨m0, hm0⟩ := hex
      have hzero : ∏ m : Fin k,
          ((if y1 m ≠ y2 m then (1 : ℂ) else 1) + (if y1 m ≠ y2 m then (-1 : ℂ) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m0) (by split_ifs; ring)
      rw [hzero, mul_zero]
  have hxi_ortho : ∀ pat1 pat2 : Fin k → Bool,
      dotProduct (star (xi pat1)) (xi pat2) = if pat1 = pat2 then 1 else 0 := by
    intro pat1 pat2
    have h1 : dotProduct (star (xi pat1)) (xi pat2) =
        ∑ y1 : Fin k → Bool, ∑ y2 : Fin k → Bool,
          star (coeff pat1 y1) * coeff pat2 y2 * dotProduct (star (basisVec y1)) (basisVec y2) := by
      simp only [dotProduct, Pi.star_apply, xi, star_sum, star_mul]
      calc ∑ v : ProductBasis d k,
            (∑ y1, star (basisVec y1 v) * star (coeff pat1 y1)) *
            (∑ y2, coeff pat2 y2 * basisVec y2 v)
          = ∑ v, ∑ y1, ∑ y2,
              star (coeff pat1 y1) * coeff pat2 y2 * (star (basisVec y1 v) * basisVec y2 v) := by
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y1 _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y2 _
            ring
        _ = ∑ y1, ∑ v, ∑ y2,
              star (coeff pat1 y1) * coeff pat2 y2 * (star (basisVec y1 v) * basisVec y2 v) :=
            Finset.sum_comm
        _ = ∑ y1, ∑ y2, ∑ v,
              star (coeff pat1 y1) * coeff pat2 y2 * (star (basisVec y1 v) * basisVec y2 v) := by
            apply Finset.sum_congr rfl; intro y1 _; exact Finset.sum_comm
        _ = ∑ y1, ∑ y2,
              star (coeff pat1 y1) * coeff pat2 y2 * ∑ v, star (basisVec y1 v) * basisVec y2 v := by
            apply Finset.sum_congr rfl; intro y1 _
            apply Finset.sum_congr rfl; intro y2 _
            rw [← Finset.mul_sum]
    rw [h1]
    simp only [hbasis_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hcoeff_rows pat1 pat2
  have huB_ortho : ∀ b1 b2 : Bool,
      ∑ a : Fin d, star (uB b1 a) * uB b2 a = if b1 = b2 then 1 else 0 := hu_ortho
  have hbasis_prod : ∀ (y s : Fin k → Bool),
      dotProduct (star (basisVec y)) (productState ψ φ' s) =
        ∏ m : Fin k, if y m then (if s m then -(s0 : ℂ) else (s0 : ℂ)) else (c0 : ℂ) := by
    intro y s
    simp only [dotProduct, Pi.star_apply, basisVec, productState, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (m : Fin k) (a : Fin d) =>
      star (uB (y m) a) * if s m = true then φ' a else ψ a)]
    apply Finset.prod_congr rfl
    intro m _
    have hloc : ∀ a, star (uB (y m) a) * (if s m then φ' a else ψ a) =
        (c0 : ℂ) * (star (uB (y m) a) * uB false a) +
        (if s m then -(s0 : ℂ) else (s0 : ℂ)) * (star (uB (y m) a) * uB true a) := by
      intro a
      cases s m
      · simp only [Bool.false_eq_true, ↓reduceIte, hψ_exp a, uB]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, hφ'_exp a, uB]; ring
    simp_rw [hloc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [huB_ortho (y m) false, huB_ortho (y m) true]
    cases y m <;> simp
  have hxi_precl : ∀ pat : Fin k → Bool,
      dotProduct (star (xi pat)) (productState ψ φ' pat) = 0 := by
    intro pat
    have h1 : dotProduct (star (xi pat)) (productState ψ φ' pat) =
        ∑ y : Fin k → Bool, star (coeff pat y) * dotProduct (star (basisVec y)) (productState ψ φ' pat) := by
      simp only [dotProduct, Pi.star_apply, xi, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [h1]
    simp_rw [hbasis_prod]
    let y0 : Fin k → Bool := fun _ => false
    have hterm : ∀ y : Fin k → Bool,
        star (coeff pat y) * (∏ m : Fin k, if y m then (if pat m then -(s0 : ℂ) else (s0 : ℂ)) else (c0 : ℂ)) =
          star invSqrt2k * (if y = y0 then -g else 1) *
            ∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ) := by
      intro y
      dsimp only [coeff, y0]
      have hprod : star (∏ m : Fin k, if y m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
          (∏ m : Fin k, if y m then (if pat m then -(s0 : ℂ) else (s0 : ℂ)) else (c0 : ℂ)) =
          ∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ) := by
        rw [star_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro m _
        cases y m
        · simp
        · cases pat m <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, star_mul, star_star, star_neg, star_one]; ring)
      have hstar_g : star (if y = fun _ => false then -star g else (1 : ℂ)) =
          if y = fun _ => false then -g else 1 := by
        split_ifs <;> simp
      calc star (invSqrt2k * (∏ m, if y m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
              (if y = fun _ => false then -star g else 1)) *
            (∏ m, if y m then (if pat m then -(s0 : ℂ) else (s0 : ℂ)) else (c0 : ℂ))
          = star invSqrt2k * star (if y = fun _ => false then -star g else 1) *
            (star (∏ m, if y m then (if pat m then (-1 : ℂ) else 1) * star z else 1) *
              (∏ m, if y m then (if pat m then -(s0 : ℂ) else (s0 : ℂ)) else (c0 : ℂ))) := by
            simp only [star_mul]; ring
        _ = star invSqrt2k * (if y = fun _ => false then -g else 1) *
            ∏ m, if y m then z * (s0 : ℂ) else (c0 : ℂ) := by
            rw [hstar_g, hprod]
    simp_rw [hterm]
    have hsplit : ∑ y : Fin k → Bool,
        star invSqrt2k * (if y = y0 then -g else 1) *
          (∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ)) =
        star invSqrt2k * (-(g + 1) * (c0 : ℂ) ^ k +
          ∑ y : Fin k → Bool, ∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0)]
      have hy0_prod : ∏ m : Fin k, (if y0 m then z * (s0 : ℂ) else (c0 : ℂ)) = (c0 : ℂ) ^ k := by
        simp [y0]
      have hrest : ∑ y ∈ Finset.univ.erase y0,
          star invSqrt2k * (if y = y0 then -g else 1) *
            (∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ)) =
          star invSqrt2k * ∑ y ∈ Finset.univ.erase y0,
            ∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        simp only [Finset.ne_of_mem_erase hy, ↓reduceIte, mul_one]
      have htotal : ∑ y : Fin k → Bool, ∏ m : Fin k, (if y m then z * (s0 : ℂ) else (c0 : ℂ)) =
          (c0 : ℂ) ^ k + ∑ y ∈ Finset.univ.erase y0,
            ∏ m : Fin k, if y m then z * (s0 : ℂ) else (c0 : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0), hy0_prod]
      simp only [↓reduceIte, hy0_prod, hrest, htotal]
      ring
    rw [hsplit, sum_bool_prod (fun _m b => if b then z * (s0 : ℂ) else (c0 : ℂ))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hgeom]
    ring
  have hxi_complete : ∀ s : Fin k → Bool,
      ∑ pat : Fin k → Bool,
        star (dotProduct (star (xi pat)) (productState ψ φ' s)) *
          dotProduct (star (xi pat)) (productState ψ φ' s) = 1 := by
    intro s
    let β : (Fin k → Bool) → ℂ := fun y => dotProduct (star (basisVec y)) (productState ψ φ' s)
    have hlin : ∀ pat : Fin k → Bool,
        dotProduct (star (xi pat)) (productState ψ φ' s) = ∑ y, star (coeff pat y) * β y := by
      intro pat
      simp only [dotProduct, Pi.star_apply, xi, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, β]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro v _
      ring
    simp_rw [hlin]
    have hexp : ∑ pat : Fin k → Bool,
        star (∑ y, star (coeff pat y) * β y) * (∑ y, star (coeff pat y) * β y) =
        ∑ y1 : Fin k → Bool, ∑ y2 : Fin k → Bool,
          (∑ pat : Fin k → Bool, coeff pat y1 * star (coeff pat y2)) * (star (β y1) * β y2) := by
      have h1 : ∀ pat, star (∑ y, star (coeff pat y) * β y) * (∑ y, star (coeff pat y) * β y) =
          ∑ y1, ∑ y2, (coeff pat y1 * star (coeff pat y2)) * (star (β y1) * β y2) := by
        intro pat
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y2 _
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y2 _
      rw [← Finset.sum_mul]
    rw [hexp]
    simp only [hcoeff_cols, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hβ_sq : ∀ y : Fin k → Bool,
        star (β y) * β y = ∏ m : Fin k, if y m then ((s0 ^ 2 : ℝ) : ℂ) else ((c0 ^ 2 : ℝ) : ℂ) := by
      intro y
      dsimp only [β]
      rw [hbasis_prod, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro m _
      cases y m
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · cases s m
        · simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        · simp only [↓reduceIte, star_neg, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
    simp_rw [hβ_sq]
    rw [sum_bool_prod (fun _m b => if b then ((s0 ^ 2 : ℝ) : ℂ) else ((c0 ^ 2 : ℝ) : ℂ))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ((c0 ^ 2 : ℝ) : ℂ) + ((s0 ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hc0s0
    simp only [h1, Finset.prod_const_one]
  exact ⟨xi, hxi_ortho, hxi_precl, hxi_complete⟩

private lemma pbr_povm_of_vectors {d k n : ℕ} (ψ φ φ' : Fin d → ℂ) (ζ : ℂ)
    (hψ : IsUnitVector ψ) (hφ' : IsUnitVector φ')
    (hζ_norm : Complex.normSq ζ = 1) (hφ'_eq : φ' = fun a => ζ * φ a)
    (xi : (Fin k → Bool) → ProductBasis d k → ℂ)
    (hxi_ortho : ∀ pat1 pat2 : Fin k → Bool,
      dotProduct (star (xi pat1)) (xi pat2) = if pat1 = pat2 then 1 else 0)
    (hxi_precl : ∀ pat : Fin k → Bool,
      dotProduct (star (xi pat)) (productState ψ φ' pat) = 0)
    (hxi_complete : ∀ s : Fin k → Bool,
      ∑ pat : Fin k → Bool,
        star (dotProduct (star (xi pat)) (productState ψ φ' s)) *
          dotProduct (star (xi pat)) (productState ψ φ' s) = 1)
    (A : Finset (Fin n)) (hA : A.card = k) :
    ∃ (E : POVM d n (2 ^ k + 1)) (ePat : (Fin k → Bool) ≃ Fin (2 ^ k)),
      (∀ s : Labeling n,
        bornProbability E (productState ψ φ s) (Fin.last (2 ^ k)) = 0) ∧
      (∀ (s : Labeling n) (pat : Fin k → Bool),
        (∀ m : Fin k, s ((A.orderEmbOfFin hA) m) = pat m) →
        bornProbability E (productState ψ φ s) (ePat pat).castSucc = 0) := by
  let projPat : (Fin k → Bool) → Matrix (ProductBasis d k) (ProductBasis d k) ℂ :=
    fun pat => Matrix.vecMulVec (xi pat) (star (xi pat))
  have hprojPat_herm : ∀ pat, (projPat pat)ᴴ = projPat pat := by
    intro pat; ext v w; simp [projPat, Matrix.vecMulVec_apply, mul_comm]
  have hprojPat_mul : ∀ pat1 pat2,
      projPat pat1 * projPat pat2 = if pat1 = pat2 then projPat pat1 else 0 := by
    intro pat1 pat2
    ext v w
    simp only [Matrix.mul_apply, projPat, Matrix.vecMulVec_apply, Pi.star_apply]
    have hfac : ∑ u : ProductBasis d k, xi pat1 v * star (xi pat1 u) * (xi pat2 u * star (xi pat2 w)) =
        (xi pat1 v * star (xi pat2 w)) * dotProduct (star (xi pat1)) (xi pat2) := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hfac, hxi_ortho]
    split_ifs with h
    · subst h; simp [Matrix.vecMulVec_apply]
    · simp
  let Psum : Matrix (ProductBasis d k) (ProductBasis d k) ℂ := ∑ pat : Fin k → Bool, projPat pat
  have hPsum_herm : Psumᴴ = Psum := by
    simp only [Psum, Matrix.conjTranspose_sum, hprojPat_herm]
  have hPsum_idem : Psum * Psum = Psum := by
    simp only [Psum, Finset.sum_mul, Finset.mul_sum, hprojPat_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  let projRest : Matrix (ProductBasis d k) (ProductBasis d k) ℂ := 1 - Psum
  have hprojRest_herm : projRestᴴ = projRest := by
    simp [projRest, hPsum_herm]
  have hprojRest_idem : projRest * projRest = projRest := by
    dsimp only [projRest]
    rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hPsum_idem]
    abel
  let ePat : (Fin k → Bool) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq (by simp)
  let baseEff : Fin (2 ^ k + 1) → Matrix (ProductBasis d k) (ProductBasis d k) ℂ :=
    Fin.lastCases projRest (fun j => projPat (ePat.symm j))
  let eff : Fin (2 ^ k + 1) → Matrix (ProductBasis d n) (ProductBasis d n) ℂ :=
    fun j => liftMat A hA (baseEff j)
  have hbase_self : ∀ j : Fin (2 ^ k + 1), (baseEff j)ᴴ * baseEff j = baseEff j := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [baseEff, Fin.lastCases_last, hprojRest_herm, hprojRest_idem]
    · intro j'
      simp only [baseEff, Fin.lastCases_castSucc, hprojPat_herm, hprojPat_mul, ↓reduceIte]
  have hpos : ∀ j : Fin (2 ^ k + 1), (eff j).PosSemidef := by
    intro j
    have heq : eff j = (eff j)ᴴ * eff j := by
      dsimp only [eff]
      rw [liftMat_conjTranspose, ← liftMat_mul, hbase_self j]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (eff j)
  have hcomp : (∑ j : Fin (2 ^ k + 1), eff j) = 1 := by
    dsimp only [eff]
    rw [liftMat_sum]
    have hsum_base : ∑ j : Fin (2 ^ k + 1), baseEff j = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [baseEff, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hreidx : ∑ j : Fin (2 ^ k), projPat (ePat.symm j) = Psum :=
        Fintype.sum_equiv ePat.symm _ _ fun _ => rfl
      rw [hreidx]
      dsimp only [projRest]
      exact add_sub_cancel _ _
    rw [hsum_base, liftMat_one]
  let E : POVM d n (2 ^ k + 1) := ⟨eff, hpos, hcomp⟩
  have hψ_norm : ∑ a : Fin d, star (ψ a) * ψ a = 1 := by
    simp_rw [star_mul_self_eq_normSq]
    exact_mod_cast hψ
  have hφ'_norm : ∑ a : Fin d, star (φ' a) * φ' a = 1 := by
    simp_rw [star_mul_self_eq_normSq]
    exact_mod_cast hφ'
  have hproj_quad : ∀ (vA : ProductBasis d k → ℂ) (pat : Fin k → Bool),
      dotProduct (star vA) ((projPat pat).mulVec vA) =
        star (dotProduct (star (xi pat)) vA) * dotProduct (star (xi pat)) vA := by
    intro vA pat
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, projPat, Matrix.vecMulVec_apply,
      star_sum, star_mul, star_star]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    ring
  refine ⟨E, ePat, ?_, ?_⟩
  · intro s
    rw [← bornProbability_phase_invariant E ψ φ ζ hζ_norm s (Fin.last (2 ^ k)), ← hφ'_eq]
    unfold bornProbability
    have heff_last : E.effect (Fin.last (2 ^ k)) = liftMat A hA projRest := by
      simp [E, eff, baseEff]
    rw [heff_last, dotProduct_liftMat_productState hψ hφ' A hA projRest s]
    let sA : Fin k → Bool := fun m => s (A.orderEmbOfFin hA m)
    let vA := productState ψ φ' sA
    have hvA_norm : dotProduct (star vA) vA = 1 := by
      simp only [dotProduct, Pi.star_apply, vA, productState, star_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (m : Fin k) (a : Fin d) =>
        star (if sA m = true then φ' a else ψ a) * if sA m = true then φ' a else ψ a)]
      apply Finset.prod_eq_one
      intro m _
      cases sA m
      · exact hψ_norm
      · exact hφ'_norm
    have hrest_val : dotProduct (star vA) (projRest.mulVec vA) = 0 := by
      dsimp only [projRest]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvA_norm]
      have hP_quad : dotProduct (star vA) (Psum.mulVec vA) =
          ∑ pat : Fin k → Bool, dotProduct (star vA) ((projPat pat).mulVec vA) := by
        simp only [Psum, dotProduct, Matrix.mulVec, Matrix.sum_apply]
        calc ∑ v, star (vA v) * ∑ w, (∑ pat, projPat pat v w) * vA w
            = ∑ v, ∑ pat, star (vA v) * ∑ w, projPat pat v w * vA w := by
              apply Finset.sum_congr rfl; intro v _
              rw [← Finset.mul_sum]
              congr 1
              calc ∑ w, (∑ pat, projPat pat v w) * vA w
                  = ∑ w, ∑ pat, projPat pat v w * vA w := by
                    apply Finset.sum_congr rfl; intro w _; exact Finset.sum_mul _ _ _
                _ = ∑ pat, ∑ w, projPat pat v w * vA w := Finset.sum_comm
          _ = ∑ pat, ∑ v, star (vA v) * ∑ w, projPat pat v w * vA w := Finset.sum_comm
      rw [hP_quad]
      simp_rw [hproj_quad vA]
      rw [hxi_complete sA, sub_self]
    rw [hrest_val, Complex.zero_re]
  · intro s pat hmatch
    rw [← bornProbability_phase_invariant E ψ φ ζ hζ_norm s (ePat pat).castSucc, ← hφ'_eq]
    unfold bornProbability
    have heff_eq : E.effect (ePat pat).castSucc = liftMat A hA (projPat pat) := by
      simp [E, eff, baseEff]
    rw [heff_eq, dotProduct_liftMat_productState hψ hφ' A hA (projPat pat) s]
    have hsA_eq : (fun m => s (A.orderEmbOfFin hA m)) = pat := funext hmatch
    rw [hsA_eq, hproj_quad (productState ψ φ' pat) pat, hxi_precl pat, mul_zero, Complex.zero_re]

private lemma exists_pbr_k_and_povm {d : ℕ} (ψ φ : Fin d → ℂ)
    (hψ : IsUnitVector ψ) (hφ : IsUnitVector φ)
    (hlo : (1 / 2 : ℝ) < squaredOverlap ψ φ) (hhi : squaredOverlap ψ φ < 1) :
    ∃ (k : ℕ), 1 ≤ k ∧
      ∀ (n : ℕ) (A : Finset (Fin n)) (hA : A.card = k),
        ∃ (E : POVM d n (2 ^ k + 1)) (ePat : (Fin k → Bool) ≃ Fin (2 ^ k)),
          (∀ s : Labeling n,
            bornProbability E (productState ψ φ s) (Fin.last (2 ^ k)) = 0) ∧
          (∀ (s : Labeling n) (pat : Fin k → Bool),
            (∀ m : Fin k, s ((A.orderEmbOfFin hA) m) = pat m) →
            bornProbability E (productState ψ φ s) (ePat pat).castSucc = 0) := by
  obtain ⟨ζ, c0, s0, u0, u1, k, z, g, hζ_norm, hc0s0, hψ_exp, hφ'_exp, hu_ortho, hk_ge1,
    hz_norm, hg_norm, hgeom⟩ := exists_pbr_params ψ φ hψ hφ hlo hhi
  let φ' : Fin d → ℂ := fun a => ζ * φ a
  have hφ' : IsUnitVector φ' := by
    unfold IsUnitVector
    simp only [φ', map_mul, hζ_norm, one_mul]
    exact hφ
  obtain ⟨xi, hxi_ortho, hxi_precl, hxi_complete⟩ :=
    exists_pbr_k_vectors ψ φ' u0 u1 c0 s0 z g hc0s0 hψ_exp hφ'_exp hu_ortho hz_norm hg_norm hgeom
  refine ⟨k, hk_ge1, fun n A hA =>
    pbr_povm_of_vectors ψ φ φ' ζ hψ hφ' hζ_norm rfl xi hxi_ortho hxi_precl hxi_complete A hA⟩

/-! ### Module 4: Measure Theory Bridge & Main Proof -/

private lemma totalMeasure_univ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) : M.totalMeasure Set.univ = (2 ^ n : ℝ≥0∞) := by
  have := M.probability
  unfold OntologicalModel.totalMeasure
  rw [Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_cast

private lemma isFiniteMeasure_totalMeasure {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) : IsFiniteMeasure M.totalMeasure := by
  refine ⟨?_⟩
  rw [totalMeasure_univ]
  exact ENNReal.pow_lt_top ENNReal.ofNat_lt_top

private lemma prepare_le_totalMeasure {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) (s : Labeling n) : M.prepare s ≤ M.totalMeasure := by
  refine Measure.le_iff.mpr fun E _ => ?_
  unfold OntologicalModel.totalMeasure
  rw [Measure.finsetSum_apply]
  exact Finset.single_le_sum (f := fun t => M.prepare t E)
    (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ s)

private lemma withDensity_posterior {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) (s : Labeling n) :
    M.totalMeasure.withDensity (M.posterior s) = M.prepare s := by
  have := M.probability
  have := isFiniteMeasure_totalMeasure M
  exact Measure.withDensity_rnDeriv_eq (M.prepare s) M.totalMeasure
    (Measure.absolutelyContinuous_of_le (prepare_le_totalMeasure M s))

private lemma withDensity_finsetSum_aux {Ω : Type u} [MeasurableSpace Ω] {ι : Type*} [DecidableEq ι]
    (μ : Measure Ω) (S : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i ∈ S, Measurable (f i)) :
    μ.withDensity (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, μ.withDensity (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + fun ω => ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, withDensity_add_left hfa, ih hfs]

private lemma ae_sum_posterior_eq_one {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) :
    ∀ᵐ ω ∂M.totalMeasure, (∑ s : Labeling n, M.posterior s ω) = 1 := by
  have := M.probability
  have := isFiniteMeasure_totalMeasure M
  have hmeas : Measurable (fun ω => ∑ s : Labeling n, M.posterior s ω) :=
    Finset.measurable_sum Finset.univ fun s _ => Measure.measurable_rnDeriv _ _
  have hwd : M.totalMeasure.withDensity (fun ω => ∑ s : Labeling n, M.posterior s ω) =
      M.totalMeasure.withDensity 1 := by
    rw [withDensity_finsetSum_aux M.totalMeasure Finset.univ (fun s => M.posterior s)
      (fun s _ => Measure.measurable_rnDeriv _ _), withDensity_one]
    change ∑ s : Labeling n, M.totalMeasure.withDensity (M.posterior s) = M.totalMeasure
    simp_rw [withDensity_posterior]
    rfl
  exact (withDensity_eq_iff_of_sigmaFinite hmeas.aemeasurable measurable_one.aemeasurable).mp hwd

private lemma ae_posterior_mul_response_eq_zero {n m : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) (response : Fin m → Ω → ℝ≥0∞)
    (hmeas : ∀ j, Measurable (response j))
    (hsum : ∀ ω, ∑ j, response j ω = 1)
    {s : Labeling n} {j : Fin m}
    (hzero : (∫⁻ ω, response j ω ∂(M.prepare s)).toReal = 0) :
    ∀ᵐ ω ∂M.totalMeasure, M.posterior s ω * response j ω = 0 := by
  have := M.probability
  have := isFiniteMeasure_totalMeasure M
  have hle1 : ∀ ω, response j ω ≤ 1 := fun ω => by
    rw [← hsum ω]
    exact Finset.single_le_sum (f := fun j => response j ω)
      (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ j)
  have hlt_top : ∫⁻ ω, response j ω ∂(M.prepare s) ≠ ⊤ := by
    have h1 : ∫⁻ ω, response j ω ∂(M.prepare s) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(M.prepare s) :=
      lintegral_mono hle1
    rw [lintegral_const, measure_univ, mul_one] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hint0 : ∫⁻ ω, response j ω ∂(M.prepare s) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with h | h
    · exact h
    · exact absurd h hlt_top
  rw [← withDensity_posterior M s] at hint0
  unfold OntologicalModel.posterior at hint0 ⊢
  rw [lintegral_withDensity_eq_lintegral_mul M.totalMeasure
      (Measure.measurable_rnDeriv _ _) (hmeas j)] at hint0
  exact (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv _ _).mul (hmeas j))).mp hint0

private lemma measurable_singlePosterior {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) (i : Fin n) (a : Bool) :
    Measurable (M.singlePosterior i a) := by
  unfold OntologicalModel.singlePosterior
  refine Finset.measurable_sum Finset.univ fun s _ => ?_
  by_cases h : s i = a
  · simp only [h, ↓reduceIte]; exact Measure.measurable_rnDeriv _ _
  · simp only [h, ↓reduceIte]; exact measurable_const

private lemma singlePosterior_add {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (M : OntologicalModel n Ω) (i : Fin n) (ω : Ω) :
    M.singlePosterior i true ω + M.singlePosterior i false ω = ∑ s : Labeling n, M.posterior s ω := by
  unfold OntologicalModel.singlePosterior
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases s i <;> simp

end Proof

end

end PhysicsCommons.PC007057

open PhysicsCommons.PC007057
open PhysicsCommons.PC007057.Proof

/-- For a fixed high-overlap pair, the finite-collection decoding error tends to zero
uniformly over joint ontological models. -/
theorem high_overlap_single_copy_decoding {d : ℕ} (ψ φ : Fin d → ℂ)
    (hψ : IsUnitVector ψ) (hφ : IsUnitVector φ)
    (hlo : (1 / 2 : ℝ) < squaredOverlap ψ φ) (hhi : squaredOverlap ψ φ < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ (Ω : Type u) [MeasurableSpace Ω] (M : OntologicalModel n Ω),
        M.HasBornRule ψ φ → M.SatisfiesPUC →
          ∃ guess : Fin n → Ω → Bool, (∀ i, Measurable (guess i)) ∧
            1 - ε ≤ M.decodingSuccess guess := by
  obtain ⟨k, hk1, hpbr⟩ := exists_pbr_k_and_povm ψ φ hψ hφ hlo hhi
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨R, hR⟩ := uncertain_card_lt_ramsey hk1 hη_pos
  let N : ℕ := max 1 (max R (Nat.ceil ((2 * (R : ℝ)) / ε)))
  refine ⟨N, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn Ω _ M hBorn hPUC
  have := M.probability
  have := isFiniteMeasure_totalMeasure M
  have hn_pos : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hn
  have hRn : R ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_eps : (2 * (R : ℝ)) / ε ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((2 * (R : ℝ)) / ε) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  -- For every k-subset A, extract a.e. preclusion from HasBornRule
  let KSub := {A : Finset (Fin n) // A.card = k}
  have hA_ae : ∀ A : KSub, ∀ᵐ ω ∂M.totalMeasure,
      (∑ s : Labeling n, M.posterior s ω = 1) →
      ∃ pat : Fin k → Bool,
        ∀ s : Labeling n, (∀ m : Fin k, s ((A.1.orderEmbOfFin A.2) m) = pat m) →
          M.posterior s ω = 0 := by
    intro A
    obtain ⟨E, ePat, hrest0, hprecl0⟩ := hpbr n A.1 A.2
    obtain ⟨resp, hresp_meas, hresp_sum, hresp_born⟩ := hBorn (2 ^ k + 1) E
    have hrest_ae : ∀ᵐ ω ∂M.totalMeasure, ∀ s : Labeling n,
        M.posterior s ω * resp (Fin.last (2 ^ k)) ω = 0 := by
      rw [ae_all_iff]
      intro s
      apply ae_posterior_mul_response_eq_zero M resp hresp_meas hresp_sum
      rw [hresp_born, hrest0]
    have hpat_ae : ∀ᵐ ω ∂M.totalMeasure, ∀ (pat : Fin k → Bool) (s : Labeling n),
        (∀ m : Fin k, s ((A.1.orderEmbOfFin A.2) m) = pat m) →
        M.posterior s ω * resp (ePat pat).castSucc ω = 0 := by
      rw [ae_all_iff]
      intro pat
      rw [ae_all_iff]
      intro s
      by_cases hm : ∀ m : Fin k, s ((A.1.orderEmbOfFin A.2) m) = pat m
      · filter_upwards [ae_posterior_mul_response_eq_zero M resp hresp_meas hresp_sum
          (by rw [hresp_born, hprecl0 s pat hm])] with ω hω _
        exact hω
      · exact Filter.Eventually.of_forall fun _ h => absurd h hm
    filter_upwards [hrest_ae, hpat_ae] with ω hrest hpat hsum1
    have hlast0 : resp (Fin.last (2 ^ k)) ω = 0 := by
      have h0 : (∑ s : Labeling n, M.posterior s ω) * resp (Fin.last (2 ^ k)) ω = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun s _ => hrest s
      rwa [hsum1, one_mul] at h0
    have hsum_cast : ∑ j : Fin (2 ^ k), resp j.castSucc ω = 1 := by
      have hs := hresp_sum ω
      rw [Fin.sum_univ_castSucc, hlast0, add_zero] at hs
      exact hs
    have hex_nz : ∃ j : Fin (2 ^ k), resp j.castSucc ω ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin (2 ^ k), resp j.castSucc ω = 0 :=
        Finset.sum_eq_zero fun j _ => hall j
      rw [h0] at hsum_cast
      exact zero_ne_one hsum_cast
    obtain ⟨j0, hj0⟩ := hex_nz
    refine ⟨ePat.symm j0, ?_⟩
    intro s hs
    have hmul0 := hpat (ePat.symm j0) s hs
    rw [Equiv.apply_symm_apply] at hmul0
    rcases mul_eq_zero.mp hmul0 with hp0 | hr0
    · exact hp0
    · exact absurd hr0 hj0
  have hAll_ae : ∀ᵐ ω ∂M.totalMeasure,
      (∑ s : Labeling n, M.posterior s ω = 1) ∧
      (∀ i j : Fin n, i ≠ j → ∀ a b : Bool,
        M.pairPosterior i j a b ω = M.singlePosterior i a ω * M.singlePosterior j b ω) ∧
      (∀ A : KSub, ∃ pat : Fin k → Bool,
        ∀ s : Labeling n, (∀ m : Fin k, s ((A.1.orderEmbOfFin A.2) m) = pat m) →
          M.posterior s ω = 0) := by
    have hpuc_all : ∀ᵐ ω ∂M.totalMeasure, ∀ (i j : Fin n), i ≠ j → ∀ a b : Bool,
        M.pairPosterior i j a b ω = M.singlePosterior i a ω * M.singlePosterior j b ω := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i ≠ j
      · rw [ae_all_iff]; intro _
        rw [ae_all_iff]; intro a
        rw [ae_all_iff]; intro b
        exact hPUC i j hij a b
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    have hprecl_all : ∀ᵐ ω ∂M.totalMeasure, ∀ A : KSub,
        (∑ s : Labeling n, M.posterior s ω = 1) →
        ∃ pat : Fin k → Bool,
          ∀ s : Labeling n, (∀ m : Fin k, s ((A.1.orderEmbOfFin A.2) m) = pat m) →
            M.posterior s ω = 0 := by
      rw [ae_all_iff]
      exact hA_ae
    filter_upwards [ae_sum_posterior_eq_one M, hpuc_all, hprecl_all] with ω hsum1 hpuc hprecl
    exact ⟨hsum1, hpuc, fun A => hprecl A hsum1⟩
  -- Define the explicit MAP decoder
  let guess : Fin n → Ω → Bool :=
    fun i ω => decide (M.singlePosterior i false ω ≤ M.singlePosterior i true ω)
  have hguess_meas : ∀ i : Fin n, Measurable (guess i) := by
    intro i
    have hset : MeasurableSet {ω | M.singlePosterior i false ω ≤ M.singlePosterior i true ω} :=
      measurableSet_le (measurable_singlePosterior M i false) (measurable_singlePosterior M i true)
    refine measurable_to_countable' fun b => ?_
    cases b
    · have : guess i ⁻¹' {false} = {ω | M.singlePosterior i false ω ≤ M.singlePosterior i true ω}ᶜ := by
        ext ω; simp [guess]
      rw [this]; exact hset.compl
    · have : guess i ⁻¹' {true} = {ω | M.singlePosterior i false ω ≤ M.singlePosterior i true ω} := by
        ext ω; simp [guess]
      rw [this]; exact hset
  refine ⟨guess, hguess_meas, ?_⟩
  -- Pointwise a.e. lower bound on ∑ i, singlePosterior i (guess i ω) ω
  have hpt_bound : ∀ᵐ ω ∂M.totalMeasure,
      ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η)) ≤
        ∑ i : Fin n, M.singlePosterior i (guess i ω) ω := by
    filter_upwards [hAll_ae] with ω ⟨hsum1, hpuc, hprecl⟩
    have hpost_ne_top : ∀ s : Labeling n, M.posterior s ω ≠ ⊤ := fun s => by
      have hle : M.posterior s ω ≤ 1 := by
        rw [← hsum1]
        exact Finset.single_le_sum (f := fun t => M.posterior t ω)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ s)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    let q : Labeling n → ℝ := fun s => (M.posterior s ω).toReal
    have hq0 : ∀ s, 0 ≤ q s := fun _ => ENNReal.toReal_nonneg
    have hq1 : ∑ s : Labeling n, q s = 1 := by
      dsimp [q]
      rw [← ENNReal.toReal_sum (fun s _ => hpost_ne_top s), hsum1, ENNReal.toReal_one]
    have hmarg_eq : ∀ (i : Fin n) (a : Bool),
        marg q i a = (M.singlePosterior i a ω).toReal := by
      intro i a
      unfold marg OntologicalModel.singlePosterior
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp [q]
      · intro s _
        split_ifs
        · exact hpost_ne_top s
        · exact ENNReal.zero_ne_top
    have hpair_eq : ∀ (i j : Fin n) (a b : Bool),
        pairMarg q i j a b = (M.pairPosterior i j a b ω).toReal := by
      intro i j a b
      unfold pairMarg OntologicalModel.pairPosterior
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp [q]
      · intro s _
        split_ifs
        · exact hpost_ne_top s
        · exact ENNReal.zero_ne_top
    have hpuc_q : ∀ i j : Fin n, i ≠ j → ∀ a b : Bool,
        pairMarg q i j a b = marg q i a * marg q j b := by
      intro i j hij a b
      rw [hpair_eq, hmarg_eq, hmarg_eq, hpuc i j hij a b, ENNReal.toReal_mul]
    have hprecl_q : ∀ (A : Finset (Fin n)) (hA : A.card = k),
        ∃ pat : Fin k → Bool,
          ∑ s : Labeling n,
            (if ∀ m : Fin k, s ((A.orderEmbOfFin hA) m) = pat m then q s else 0) = 0 := by
      intro A hA
      obtain ⟨pat, hpat⟩ := hprecl ⟨A, hA⟩
      refine ⟨pat, ?_⟩
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with hm
      · simp [q, hpat s hm]
      · rfl
    let U := Finset.univ.filter (fun i : Fin n => η ≤ marg q i true ∧ η ≤ marg q i false)
    have hU_lt : U.card < R := hR q hq0 hq1 hpuc_q hprecl_q
    have hUc_card : n - R ≤ Uᶜ.card := by
      have hadd := Finset.card_add_card_compl U
      rw [Fintype.card_fin] at hadd
      omega
    have hsingle_ne_top : ∀ i a, M.singlePosterior i a ω ≠ ⊤ := fun i a => by
      have hle : M.singlePosterior i a ω ≤ 1 := by
        rw [← hsum1]
        unfold OntologicalModel.singlePosterior
        exact Finset.sum_le_sum fun s _ => by split_ifs <;> [exact le_rfl; exact zero_le]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hsingle_good : ∀ i ∈ Uᶜ,
        ENNReal.ofReal (1 - η) ≤ M.singlePosterior i (guess i ω) ω := by
      intro i hi
      have hnotU : ¬ (η ≤ marg q i true ∧ η ≤ marg q i false) := by
        have := Finset.mem_compl.mp hi
        simpa [U] using this
      have hsum_i : marg q i true + marg q i false = 1 := by
        rw [hmarg_eq, hmarg_eq, ← ENNReal.toReal_add (hsingle_ne_top i true) (hsingle_ne_top i false),
          singlePosterior_add, hsum1, ENNReal.toReal_one]
      have hmax_ge : 1 - η ≤ max (marg q i true) (marg q i false) := by
        by_cases ht : η ≤ marg q i true
        · have hf : marg q i false < η := lt_of_not_ge fun h => hnotU ⟨ht, h⟩
          exact le_trans (by linarith) (le_max_left _ _)
        · have ht' : marg q i true < η := lt_of_not_ge ht
          exact le_trans (by linarith) (le_max_right _ _)
      have hguess_max : max (M.singlePosterior i true ω) (M.singlePosterior i false ω) =
          M.singlePosterior i (guess i ω) ω := by
        dsimp [guess]
        by_cases hle : M.singlePosterior i false ω ≤ M.singlePosterior i true ω
        · simp [hle]
        · push Not at hle
          simp [not_le.mpr hle, max_eq_right hle.le]
      rw [← hguess_max]
      have hmax_toReal : max (marg q i true) (marg q i false) =
          (max (M.singlePosterior i true ω) (M.singlePosterior i false ω)).toReal := by
        rw [hmarg_eq, hmarg_eq]
        exact (ENNReal.toReal_max (hsingle_ne_top i true) (hsingle_ne_top i false)).symm
      rw [hmax_toReal] at hmax_ge
      have hmax_ne_top : max (M.singlePosterior i true ω) (M.singlePosterior i false ω) ≠ ⊤ :=
        lt_top_iff_ne_top.mp (max_lt (lt_top_iff_ne_top.mpr (hsingle_ne_top i true))
          (lt_top_iff_ne_top.mpr (hsingle_ne_top i false)))
      calc ENNReal.ofReal (1 - η)
          ≤ ENNReal.ofReal (max (M.singlePosterior i true ω) (M.singlePosterior i false ω)).toReal :=
            ENNReal.ofReal_le_ofReal hmax_ge
        _ = max (M.singlePosterior i true ω) (M.singlePosterior i false ω) :=
            ENNReal.ofReal_toReal hmax_ne_top
    calc ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η))
        = ((n - R : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - η) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ (Uᶜ.card : ℝ≥0∞) * ENNReal.ofReal (1 - η) := by
          gcongr
      _ = ∑ _i ∈ Uᶜ, ENNReal.ofReal (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Uᶜ, M.singlePosterior i (guess i ω) ω :=
          Finset.sum_le_sum fun i hi => hsingle_good i hi
      _ ≤ ∑ i : Fin n, M.singlePosterior i (guess i ω) ω :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
  -- Connect decodingSuccess to ∫⁻ ω, ∑ i, M.singlePosterior i (guess i ω) ω ∂M.totalMeasure
  have hnum_eq :
      ∑ i : Fin n, ∑ s : Labeling n, (M.prepare s {ω | guess i ω = s i}).toReal =
        (∫⁻ ω, (∑ i : Fin n, M.singlePosterior i (guess i ω) ω) ∂M.totalMeasure).toReal := by
    have hterm : ∀ (i : Fin n) (s : Labeling n),
        M.prepare s {ω | guess i ω = s i} =
          ∫⁻ ω, (if guess i ω = s i then M.posterior s ω else 0) ∂M.totalMeasure := by
      intro i s
      have hset : MeasurableSet {ω | guess i ω = s i} :=
        (hguess_meas i) (MeasurableSet.singleton (s i))
      rw [← withDensity_posterior M s, withDensity_apply _ hset, ← lintegral_indicator hset]
      congr 1
      ext ω
      simp [Set.indicator]
    have hfin_is : ∀ (i : Fin n) (s : Labeling n), M.prepare s {ω | guess i ω = s i} ≠ ⊤ :=
      fun i s => measure_ne_top _ _
    have hfin_i : ∀ i : Fin n, (∑ s : Labeling n, M.prepare s {ω | guess i ω = s i}) ≠ ⊤ :=
      fun i => ENNReal.sum_ne_top.mpr fun s _ => hfin_is i s
    have hsum_toReal :
        ∑ i : Fin n, ∑ s : Labeling n, (M.prepare s {ω | guess i ω = s i}).toReal =
          (∑ i : Fin n, ∑ s : Labeling n, M.prepare s {ω | guess i ω = s i}).toReal := by
      rw [ENNReal.toReal_sum (fun i _ => hfin_i i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_sum (fun s _ => hfin_is i s)]
    rw [hsum_toReal]
    congr 1
    simp_rw [hterm]
    have hmeas_term : ∀ (i : Fin n) (s : Labeling n),
        Measurable (fun ω => if guess i ω = s i then M.posterior s ω else 0) := by
      intro i s
      have hset : MeasurableSet {ω | guess i ω = s i} :=
        (hguess_meas i) (MeasurableSet.singleton (s i))
      exact Measurable.ite hset (Measure.measurable_rnDeriv _ _) measurable_const
    have hinner : ∀ i : Fin n,
        ∑ s : Labeling n, ∫⁻ ω, (if guess i ω = s i then M.posterior s ω else 0) ∂M.totalMeasure =
          ∫⁻ ω, M.singlePosterior i (guess i ω) ω ∂M.totalMeasure := by
      intro i
      rw [← lintegral_finsetSum Finset.univ (fun s _ => hmeas_term i s)]
      congr 1
      ext ω
      unfold OntologicalModel.singlePosterior
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : guess i ω = s i
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hinner]
    rw [← lintegral_finsetSum Finset.univ (fun i _ => by
      have hfun : (fun ω => M.singlePosterior i (guess i ω) ω) =
          fun ω => ∑ s : Labeling n, if guess i ω = s i then M.posterior s ω else 0 := by
        ext ω; unfold OntologicalModel.singlePosterior
        apply Finset.sum_congr rfl; intro s _
        by_cases h : guess i ω = s i
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hfun]
      exact Finset.measurable_sum Finset.univ fun s _ => hmeas_term i s)]
  -- Integrate the a.e. lower bound
  have hint_ge : ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η)) * (2 ^ n : ℝ≥0∞) ≤
      ∫⁻ ω, (∑ i : Fin n, M.singlePosterior i (guess i ω) ω) ∂M.totalMeasure := by
    calc ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η)) * (2 ^ n : ℝ≥0∞)
        = ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η)) * M.totalMeasure Set.univ := by
          rw [totalMeasure_univ]
      _ = ∫⁻ _ω, ENNReal.ofReal (((n - R : ℕ) : ℝ) * (1 - η)) ∂M.totalMeasure := by
          rw [lintegral_const]
      _ ≤ ∫⁻ ω, (∑ i : Fin n, M.singlePosterior i (guess i ω) ω) ∂M.totalMeasure :=
          lintegral_mono_ae hpt_bound
  have hint_ne_top :
      (∫⁻ ω, (∑ i : Fin n, M.singlePosterior i (guess i ω) ω) ∂M.totalMeasure) ≠ ⊤ := by
    have hle : ∫⁻ ω, (∑ i : Fin n, M.singlePosterior i (guess i ω) ω) ∂M.totalMeasure ≤
        ∫⁻ _ω, (n : ℝ≥0∞) ∂M.totalMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_sum_posterior_eq_one M] with ω hsum1
      calc ∑ i : Fin n, M.singlePosterior i (guess i ω) ω
          ≤ ∑ _i : Fin n, (1 : ℝ≥0∞) := by
            apply Finset.sum_le_sum
            intro i _
            rw [← hsum1]
            unfold OntologicalModel.singlePosterior
            exact Finset.sum_le_sum fun s _ => by split_ifs <;> [exact le_rfl; exact zero_le]
        _ = (n : ℝ≥0∞) := by simp
    rw [lintegral_const, totalMeasure_univ] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) hle
  have hnum_ge : (((n - R : ℕ) : ℝ) * (1 - η)) * (2 : ℝ) ^ n ≤
      ∑ i : Fin n, ∑ s : Labeling n, (M.prepare s {ω | guess i ω = s i}).toReal := by
    rw [hnum_eq]
    have h1 := ENNReal.toReal_mono hint_ne_top hint_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (by linarith)),
      ENNReal.toReal_pow] at h1
    simpa using h1
  unfold OntologicalModel.decodingSuccess
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ hden_pos]
  have hcast : ((n - R : ℕ) : ℝ) = (n : ℝ) - (R : ℝ) := Nat.cast_sub hRn
  have hRn_eps : (R : ℝ) / (n : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h2 : 2 * (R : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_eps
    linarith
  have hkey : 1 - ε ≤ (((n : ℝ) - (R : ℝ)) / (n : ℝ)) * (1 - η) := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1 : ((n : ℝ) - (R : ℝ)) / (n : ℝ) = 1 - (R : ℝ) / (n : ℝ) := by field_simp [hnR.ne']
    rw [h1]
    have hR0 : 0 ≤ (R : ℝ) / (n : ℝ) := by positivity
    nlinarith
  calc (1 - ε) * ((n : ℝ) * (2 : ℝ) ^ n)
      ≤ ((((n : ℝ) - (R : ℝ)) / (n : ℝ)) * (1 - η)) * ((n : ℝ) * (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hkey hden_pos.le
    _ = (((n - R : ℕ) : ℝ) * (1 - η)) * (2 : ℝ) ^ n := by
        rw [hcast]
        have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
        field_simp [hnR]
    _ ≤ ∑ i : Fin n, ∑ s : Labeling n, (M.prepare s {ω | guess i ω = s i}).toReal := hnum_ge
