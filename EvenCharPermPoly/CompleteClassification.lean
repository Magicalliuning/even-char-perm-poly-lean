module

public import EvenCharPermPoly.FiniteFieldBasics
public import EvenCharPermPoly.GeneralCriteria
public import EvenCharPermPoly.ExplicitCases
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Complete Classification in the Case `k = 1` (Section 5 of arXiv:2612.46533)

This module proves:
- Theorem 11 (`pi_image_subspace_iff_proof`, Theorem `subspace` in arXiv:2612.46533),
- Lemma 12 (`bilinear_vanishing_exists` and `bilinear_vanishing_all_iff`, Lemma `bilinear`),
- Theorem 12 (`perm_k1_classification_proof`, Theorem `classification`),
- Theorem 13 (`perm_k1_artin_schreier_iff_proof`, final theorem of Section 5).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace EvenCharPermPoly

section CompleteClassification

open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [CharP F 2]
  [Field K] [Fintype K] [Algebra F K]

/-! ### Subfield as `IntermediateField` -/

/-- The subfield `{x ∈ K | x^(q^m) = x}` as an `IntermediateField F K`. -/
def subIntField (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [Fintype K] [Algebra F K] (m : ℕ) : IntermediateField F K where
  carrier := {x : K | x ^ (Fintype.card F ^ m) = x}
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [pow_q_add (F := F), ha, hb]
  zero_mem' := zero_pow (pow_ne_zero _ (card_F_pos (F := F)).ne')
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha]
  algebraMap_mem' c := by rw [Set.mem_ofPred_eq]; exact pow_q_algebraMap (F := F) m c

lemma finrank_subIntField {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    Module.finrank F (subIntField F K m) = m := by
  let e : subIntField F K m ≃ₗ[F] subF F K m :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_subF_of_dvd hm0 hmn]

lemma coe_trSum_subIntField {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K)
    [Fintype (subIntField F K m)] (x : subIntField F K m) :
    ((trSum F (subIntField F K m) 1 x : subIntField F K m) : K) = relTr F K m 1 x.1 := by
  rw [trSum_one_apply, finrank_subIntField hm0 hmn]
  simp only [AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_pow]
  change (∑ i ∈ Finset.range m, x.1 ^ (Fintype.card F ^ i)) =
    ∑ i ∈ Finset.range (m / 1), x.1 ^ (Fintype.card F ^ (1 * i))
  simp only [Nat.div_one, one_mul]

/-! ### Vanishing `q`-linearized polynomials for `F`-subspaces of `K` -/

private lemma add_self_poly {F K : Type} [Field F] [CharP F 2] [Field K] [Algebra F K]
    (P : Polynomial K) : P + P = 0 := by
  ext n; rw [Polynomial.coeff_add, Polynomial.coeff_zero]; exact add_self_K F _

private lemma natDegree_sum_lt_of_forall_lt {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) {d : ℕ} (hd : 0 < d)
    (h : ∀ i ∈ s, (f i).natDegree < d) : (∑ i ∈ s, f i).natDegree < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma natDegree_sum_le_of_forall_le {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) {d : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma pow_two_add_poly {F K : Type} [Field F] [CharP F 2] [Field K] [Algebra F K]
    (j : ℕ) (P Q : Polynomial K) :
    (P + Q) ^ (2 ^ j) = P ^ (2 ^ j) + Q ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, pow_two, add_mul, mul_add, mul_add, ← pow_two, ← pow_two,
      ← pow_mul, ← pow_mul, ← pow_succ]
    have hcomm : P ^ 2 ^ j * Q ^ 2 ^ j + Q ^ 2 ^ j * P ^ 2 ^ j = 0 := by
      rw [mul_comm (Q ^ 2 ^ j)]; exact add_self_poly (F := F) _
    calc P ^ 2 ^ (j + 1) + P ^ 2 ^ j * Q ^ 2 ^ j + (Q ^ 2 ^ j * P ^ 2 ^ j + Q ^ 2 ^ (j + 1))
        = P ^ 2 ^ (j + 1) + Q ^ 2 ^ (j + 1) +
            (P ^ 2 ^ j * Q ^ 2 ^ j + Q ^ 2 ^ j * P ^ 2 ^ j) := by ring
      _ = P ^ 2 ^ (j + 1) + Q ^ 2 ^ (j + 1) := by rw [hcomm, add_zero]

private lemma pow_q_add_poly {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Algebra F K]
    (i : ℕ) (P Q : Polynomial K) :
    (P + Q) ^ (Fintype.card F ^ i) = P ^ (Fintype.card F ^ i) + Q ^ (Fintype.card F ^ i) := by
  have hq : Fintype.card F ^ i = 2 ^ (Nat.log 2 (Fintype.card F) * i) := by
    rw [pow_mul, ← card_F_eq_two_pow (F := F)]
  rw [hq]; exact pow_two_add_poly (F := F) _ P Q

private lemma pow_q_sum_poly {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Algebra F K]
    {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (i : ℕ) :
    (∑ x ∈ s, f x) ^ (Fintype.card F ^ i) = ∑ x ∈ s, (f x) ^ (Fintype.card F ^ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero i (card_F_pos (F := F)).ne')]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_q_add_poly (F := F), ih]

omit [Fintype K] in
private lemma prod_X_add_algebraMap_F :
    (∏ c : F, (Polynomial.X + Polynomial.C (algebraMap F K c))) =
      Polynomial.X ^ Fintype.card F + Polynomial.X := by
  classical
  set q := Fintype.card F
  have hq1 : 1 < q := one_lt_card_F (F := F)
  set P : Polynomial K := ∏ c : F, (Polynomial.X + Polynomial.C (algebraMap F K c))
  set Q : Polynomial K := Polynomial.X ^ q + Polynomial.X
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)
  have hP_deg : P.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)]
    simp [q]
  have hQ_deg : Q.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
      simp [Polynomial.natDegree_X, hq1]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
    have h1q : (1 : ℕ) ≠ q := by omega
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, ↓reduceIte, h1q, add_zero]
  -- `P - Q` has degree `< q` and vanishes on all `q` elements of `algebraMap F K '' F`.
  by_contra hne
  have hD_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg_lt : (P - Q).natDegree < q := by
    apply lt_of_le_of_ne (le_trans (Polynomial.natDegree_sub_le P Q) (by rw [hP_deg, hQ_deg]; simp))
    intro heq
    have hlc : (P - Q).coeff q = 0 := by
      rw [Polynomial.coeff_sub, ← hP_deg, ← Polynomial.leadingCoeff, hP_monic.leadingCoeff]
      have hQlc : Q.coeff q = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [hP_deg, hQlc, sub_self]
    have hlc_ne : (P - Q).coeff q ≠ 0 := by
      rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    exact hlc_ne hlc
  set S : Finset K := Finset.univ.image (algebraMap F K)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective F K), Finset.card_univ]
  have hS_sub : S ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
    have hP0 : P.eval (algebraMap F K c) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ c) (add_self_K F _)
    have hQ0 : Q.eval (algebraMap F K c) = 0 := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, pow_card_F_eq_self, add_self_K F]
    rw [hP0, hQ0]
  have hcard_le : S.card ≤ (P - Q).natDegree :=
    le_trans (Finset.card_le_card hS_sub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  omega

/-- Every `r`-dimensional `F`-subspace `W ≤ K` has vanishing polynomial
`∏_{w ∈ W} (X + w) = ∑_{i=0}^r a_i X^(q^i)` with `a_0 ≠ 0` and `a_r = 1`. -/
private lemma vanishingPoly_qLinear (W : Submodule F K) :
    ∃ a : Fin (Module.finrank F W + 1) → K,
      a 0 ≠ 0 ∧
      a ⟨Module.finrank F W, Nat.lt_succ_self _⟩ = 1 ∧
      (∏ w ∈ (W : Set K).toFinset, (Polynomial.X + Polynomial.C w)) =
        ∑ i : Fin (Module.finrank F W + 1),
          Polynomial.C (a i) * Polynomial.X ^ (Fintype.card F ^ i.1) := by
  classical
  set q := Fintype.card F
  have hq1 : 1 < q := one_lt_card_F (F := F)
  suffices h : ∀ r : ℕ, ∀ W : Submodule F K, Module.finrank F W = r →
      ∃ a : Fin (r + 1) → K,
        a 0 ≠ 0 ∧
        a ⟨r, Nat.lt_succ_self _⟩ = 1 ∧
        (∏ w ∈ (W : Set K).toFinset, (Polynomial.X + Polynomial.C w)) =
          ∑ i : Fin (r + 1), Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1) by
    exact h (Module.finrank F W) W rfl
  intro r
  induction r with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hbot
    refine ⟨fun _ => 1, one_ne_zero, rfl, ?_⟩
    have hset : ((⊥ : Submodule F K) : Set K).toFinset = {0} := by
      ext x; simp
    rw [hset, Finset.prod_singleton, map_zero, add_zero]
    simp
  | succ r ih =>
    intro W hW
    let b : Module.Basis (Fin (r + 1)) F W := Module.finBasisOfFinrankEq F W hW
    set w : K := (b ⟨r, Nat.lt_succ_self r⟩ : K)
    set W₀ : Submodule F K :=
      Submodule.span F (Set.range (fun i : Fin r => (b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : K)))
    have hW₀_le : W₀ ≤ W := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (b ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2
    have hind : LinearIndependent F (fun i : Fin r => (b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : K)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsumW : (∑ j : Fin (r + 1),
          (if h : j.1 < r then g ⟨j.1, h⟩ else (0 : F)) • b j) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_zero, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false,
          zero_smul, add_zero, AddSubmonoidClass.coe_finsetSum]
        convert hg using 1; apply Finset.sum_congr rfl; intro i _; rfl
      have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumW
      intro i
      have hi := h0 ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      simpa [i.2] using hi
    have hW₀_dim : Module.finrank F W₀ = r := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hw_not : w ∉ W₀ := by
      intro hw
      have hbW₀ : ∀ x (hx : x ∈ W₀), (b.repr ⟨x, hW₀_le hx⟩) ⟨r, Nat.lt_succ_self r⟩ = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          change (b.repr (b ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) ⟨r, Nat.lt_succ_self r⟩ = 0
          rw [b.repr_self, Finsupp.single_eq_of_ne (by intro h; have hi := i.2; have hv := congrArg Fin.val h; dsimp at hv; omega)]
        · change (b.repr 0) _ = 0; simp
        · intro x y hx hy ihx ihy
          change (b.repr (⟨x, hW₀_le hx⟩ + ⟨y, hW₀_le hy⟩)) _ = 0
          rw [map_add, Finsupp.add_apply, ihx, ihy, add_zero]
        · intro c x hx ihx
          change (b.repr (c • ⟨x, hW₀_le hx⟩)) _ = 0
          rw [map_smul, Finsupp.smul_apply, ihx, smul_zero]
      have h1 : (b.repr (b ⟨r, Nat.lt_succ_self r⟩)) ⟨r, Nat.lt_succ_self r⟩ = 1 := by
        rw [b.repr_self, Finsupp.single_eq_same]
      have h0 := hbW₀ w hw
      exact one_ne_zero (h1.symm.trans h0)
    obtain ⟨a, ha0, har, hP₀⟩ := ih W₀ hW₀_dim
    set P₀ : Polynomial K := ∏ u ∈ (W₀ : Set K).toFinset, (Polynomial.X + Polynomial.C u)
    -- `W` bijects with `F × W₀` via `(c, u) ↦ c • w + u`.
    have hW_biject : ∀ z : K, z ∈ W ↔ ∃ c : F, ∃ u ∈ W₀, z = algebraMap F K c * w + u := by
      intro z
      constructor
      · intro hz
        let coords := b.repr ⟨z, hz⟩
        refine ⟨coords ⟨r, Nat.lt_succ_self r⟩,
          ∑ i : Fin r, coords ⟨i.1, Nat.lt_succ_of_lt i.2⟩ • (b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : K),
          Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), ?_⟩
        have hrepr : (⟨z, hz⟩ : W) = ∑ j : Fin (r + 1), coords j • b j :=
          (b.sum_repr ⟨z, hz⟩).symm
        have hval := congrArg Subtype.val hrepr
        rw [Fin.sum_univ_castSucc, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum] at hval
        simp only [SetLike.val_smul, Algebra.smul_def] at hval ⊢
        rw [hval, add_comm]
        rfl
      · rintro ⟨c, u, hu, rfl⟩
        rw [← Algebra.smul_def]
        exact Submodule.add_mem W (Submodule.smul_mem W c (b ⟨r, Nat.lt_succ_self r⟩).2) (hW₀_le hu)
    -- Injectivity of `(c, u) ↦ c • w + u` on `F × W₀`:
    have hinj_cu : ∀ c₁ c₂ : F, ∀ u₁ ∈ W₀, ∀ u₂ ∈ W₀,
        algebraMap F K c₁ * w + u₁ = algebraMap F K c₂ * w + u₂ → c₁ = c₂ ∧ u₁ = u₂ := by
      intro c₁ c₂ u₁ hu₁ u₂ hu₂ heq
      have hsub : algebraMap F K (c₁ + c₂) * w = u₁ + u₂ := by
        rw [map_add, add_mul]
        have h0 : (algebraMap F K c₁ * w + u₁) + (algebraMap F K c₂ * w + u₂) = 0 := by
          rw [heq, add_self_K F]
        have h1 : (algebraMap F K c₁ * w + algebraMap F K c₂ * w) + (u₁ + u₂) = 0 := by
          calc _ = (algebraMap F K c₁ * w + u₁) + (algebraMap F K c₂ * w + u₂) := by ring
            _ = 0 := h0
        exact (add_eq_zero_iff_eq_K F _ _).mp h1
      have hc12 : c₁ + c₂ = 0 := by
        by_contra hne
        have hw_mem : w ∈ W₀ := by
          have : w = (c₁ + c₂)⁻¹ • (u₁ + u₂) := by
            rw [Algebra.smul_def, ← hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
          rw [this]; exact Submodule.smul_mem W₀ _ (Submodule.add_mem W₀ hu₁ hu₂)
        exact hw_not hw_mem
      have hc_eq : c₁ = c₂ := by
        have h0 : algebraMap F K (c₁ + c₂) = 0 := by rw [hc12, map_zero]
        rw [map_add] at h0
        exact FaithfulSMul.algebraMap_injective F K ((add_eq_zero_iff_eq_K F _ _).mp h0)
      subst hc_eq
      rw [add_self_K F, map_zero, zero_mul] at hsub
      exact ⟨rfl, (add_eq_zero_iff_eq_K F u₁ u₂).mp hsub.symm⟩
    -- Rewrite `∏_{z ∈ W} (X + C z) = ∏_{c : F} ∏_{u ∈ W₀} (X + C (c*w + u))`.
    have hprod_split :
        (∏ z ∈ (W : Set K).toFinset, (Polynomial.X + Polynomial.C z)) =
          ∏ c : F, ∏ u ∈ (W₀ : Set K).toFinset,
            (Polynomial.X + Polynomial.C (algebraMap F K c * w + u)) := by
      have hset : (W : Set K).toFinset =
          ((Finset.univ : Finset F) ×ˢ (W₀ : Set K).toFinset).image
            (fun p : F × K => algebraMap F K p.1 * w + p.2) := by
        ext z
        simp only [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and, hW_biject]
        constructor
        · rintro ⟨c, u, hu, rfl⟩; exact ⟨(c, u), hu, rfl⟩
        · rintro ⟨⟨c, u⟩, hu, rfl⟩; exact ⟨c, u, hu, rfl⟩
      rw [hset, Finset.prod_image]
      · rw [Finset.prod_product]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_product, Finset.mem_univ, true_and,
          Set.mem_toFinset, SetLike.mem_coe] at hp₁ hp₂
        have ⟨hc, hu⟩ := hinj_cu p₁.1 p₂.1 p₁.2 hp₁ p₂.2 hp₂ heq
        exact Prod.ext hc hu
    -- For any `y : K`, `∏_{u ∈ W₀} (X + C (y + u)) = P₀ + C (P₀.eval y)`.
    have hP₀_shift : ∀ y : K,
        (∏ u ∈ (W₀ : Set K).toFinset, (Polynomial.X + Polynomial.C (y + u))) =
          P₀ + Polynomial.C (P₀.eval y) := by
      intro y
      have hcomp : (∏ u ∈ (W₀ : Set K).toFinset, (Polynomial.X + Polynomial.C (y + u))) =
          P₀.comp (Polynomial.X + Polynomial.C y) := by
        simp only [P₀, Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, map_add, add_assoc]
      rw [hcomp, hP₀]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_q_add_poly (F := F) i.1, mul_add]
    -- `P₀.eval (algebraMap F K c * w) = algebraMap F K c * P₀.eval w`.
    have hP₀_smul : ∀ c : F, P₀.eval (algebraMap F K c * w) = algebraMap F K c * P₀.eval w := by
      intro c
      rw [hP₀]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, pow_q_algebraMap (F := F) i.1 c]; ring
    set γ : K := P₀.eval w
    have hγ0 : γ ≠ 0 := by
      simp only [γ, P₀, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro u hu h0
      rw [Set.mem_toFinset, SetLike.mem_coe] at hu
      have heq : w = u := (add_eq_zero_iff_eq_K F w u).mp h0
      exact hw_not (heq ▸ hu)
    -- Apply `prod_X_add_algebraMap_F` composed with `P₀ * C γ⁻¹` and scaled by `C (γ^q)`.
    have hprod_eq :
        (∏ c : F, (P₀ + Polynomial.C (algebraMap F K c * γ))) =
          P₀ ^ q + Polynomial.C (γ ^ (q - 1)) * P₀ := by
      have h1 := congrArg (fun R => R.comp (P₀ * Polynomial.C γ⁻¹) * Polynomial.C (γ ^ q))
        (prod_X_add_algebraMap_F (F := F) (K := K))
      have hL : (∏ c : F, (Polynomial.X + Polynomial.C (algebraMap F K c))).comp
            (P₀ * Polynomial.C γ⁻¹) * Polynomial.C (γ ^ q) =
          ∏ c : F, (P₀ + Polynomial.C (algebraMap F K c * γ)) := by
        rw [Polynomial.prod_comp]
        have hCq : Polynomial.C (γ ^ q) = ∏ _c : F, Polynomial.C γ := by
          rw [Finset.prod_const, Finset.card_univ, ← map_pow]
        rw [hCq, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro c _
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_mul,
          mul_assoc, ← map_mul, inv_mul_cancel₀ hγ0, map_one, mul_one]
      have hR : (Polynomial.X ^ q + Polynomial.X).comp (P₀ * Polynomial.C γ⁻¹) *
            Polynomial.C (γ ^ q) = P₀ ^ q + Polynomial.C (γ ^ (q - 1)) * P₀ := by
        simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, add_mul]
        have h1' : P₀ ^ q * Polynomial.C γ⁻¹ ^ q * Polynomial.C (γ ^ q) = P₀ ^ q := by
          rw [mul_assoc, ← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero q hγ0),
            map_one, mul_one]
        have h2' : P₀ * Polynomial.C γ⁻¹ * Polynomial.C (γ ^ q) =
            Polynomial.C (γ ^ (q - 1)) * P₀ := by
          rw [mul_assoc, ← map_mul, mul_comm P₀]
          congr 2
          have hqpos : 1 ≤ q := by omega
          calc γ⁻¹ * γ ^ q = γ⁻¹ * (γ * γ ^ (q - 1)) := by
                rw [← pow_succ', Nat.sub_add_cancel hqpos]
            _ = γ ^ (q - 1) := inv_mul_cancel_left₀ hγ0 _
        rw [h1', h2']
      rw [hL, hR] at h1
      exact h1
    -- Combine into `∏_{z ∈ W} (X + C z) = P₀^q + C (γ^(q-1)) * P₀`.
    have hPW : (∏ z ∈ (W : Set K).toFinset, (Polynomial.X + Polynomial.C z)) =
        P₀ ^ q + Polynomial.C (γ ^ (q - 1)) * P₀ := by
      rw [hprod_split]
      have hinner : ∀ c : F,
          (∏ u ∈ (W₀ : Set K).toFinset, (Polynomial.X + Polynomial.C (algebraMap F K c * w + u))) =
            P₀ + Polynomial.C (algebraMap F K c * γ) := by
        intro c; rw [hP₀_shift, hP₀_smul]
      simp_rw [hinner]
      exact hprod_eq
    -- Expand `P₀^q + C (γ^(q-1)) * P₀` in terms of `X^(q^i)`.
    let a' : Fin (r + 2) → K := fun i =>
      if h0 : i.1 = 0 then γ ^ (q - 1) * a 0
      else if hr : i.1 = r + 1 then (a ⟨r, Nat.lt_succ_self r⟩) ^ q
      else (a ⟨i.1 - 1, by omega⟩) ^ q + γ ^ (q - 1) * a ⟨i.1, by omega⟩
    refine ⟨a', ?_, ?_, ?_⟩
    · simp only [a', Fin.val_zero, ↓reduceDIte]
      exact mul_ne_zero (pow_ne_zero _ hγ0) ha0
    · simp only [a', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, har, one_pow]
    · rw [hPW, hP₀]
      have hP₀q : (∑ i : Fin (r + 1), Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1)) ^ q =
          ∑ i : Fin (r + 1), Polynomial.C ((a i) ^ q) * Polynomial.X ^ (q ^ (i.1 + 1)) := by
        have h1 := pow_q_sum_poly (F := F) (Finset.univ : Finset (Fin (r + 1)))
          (fun i => Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1)) 1
        simp only [pow_one] at h1
        rw [h1]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
      rw [hP₀q, Finset.mul_sum]
      -- Split `∑ i : Fin (r + 2)` by `Fin.sum_univ_succ` and `Fin.sum_univ_castSucc`.
      have hL_split :
          (∑ i : Fin (r + 1), Polynomial.C ((a i) ^ q) * Polynomial.X ^ (q ^ (i.1 + 1))) +
          (∑ i : Fin (r + 1), Polynomial.C (γ ^ (q - 1)) * (Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1))) =
          Polynomial.C (γ ^ (q - 1) * a 0) * Polynomial.X ^ (q ^ 0) +
          (∑ i : Fin r, Polynomial.C ((a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ q +
              γ ^ (q - 1) * a ⟨i.1 + 1, by omega⟩) * Polynomial.X ^ (q ^ (i.1 + 1))) +
          Polynomial.C ((a ⟨r, Nat.lt_succ_self r⟩) ^ q) * Polynomial.X ^ (q ^ (r + 1)) := by
        rw [Fin.sum_univ_castSucc (f := fun i : Fin (r + 1) =>
              Polynomial.C ((a i) ^ q) * Polynomial.X ^ (q ^ (i.1 + 1))),
            Fin.sum_univ_succ (f := fun i : Fin (r + 1) =>
              Polynomial.C (γ ^ (q - 1)) * (Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1)))]
        simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, ← mul_assoc,
          ← map_mul]
        have hmid :
            (∑ x : Fin r, Polynomial.C ((a x.castSucc) ^ q) * Polynomial.X ^ (q ^ (x.1 + 1))) +
            (∑ x : Fin r, Polynomial.C (γ ^ (q - 1) * a x.succ) * Polynomial.X ^ (q ^ (x.1 + 1))) =
            ∑ i : Fin r, Polynomial.C ((a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ q +
              γ ^ (q - 1) * a ⟨i.1 + 1, by omega⟩) * Polynomial.X ^ (q ^ (i.1 + 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_add, add_mul]; rfl
        have hlast_eq : (Fin.last r : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := rfl
        rw [hlast_eq]
        calc _ = Polynomial.C (γ ^ (q - 1) * a 0) * Polynomial.X ^ (q ^ 0) +
              ((∑ x : Fin r, Polynomial.C ((a x.castSucc) ^ q) * Polynomial.X ^ (q ^ (x.1 + 1))) +
               (∑ x : Fin r, Polynomial.C (γ ^ (q - 1) * a x.succ) * Polynomial.X ^ (q ^ (x.1 + 1)))) +
              Polynomial.C ((a ⟨r, Nat.lt_succ_self r⟩) ^ q) * Polynomial.X ^ (q ^ (r + 1)) := by
                ring
          _ = _ := by rw [hmid]
      rw [hL_split]
      symm
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [a', Fin.val_zero, ↓reduceDIte, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
        Nat.succ_ne_zero]
      have hmid2 :
          (∑ x : Fin r, Polynomial.C (if h : x.1 + 1 = r + 1 then (a ⟨r, Nat.lt_succ_self r⟩) ^ q
            else (a ⟨x.1 + 1 - 1, by omega⟩) ^ q + γ ^ (q - 1) * a ⟨x.1 + 1, by omega⟩) *
            Polynomial.X ^ (q ^ (x.1 + 1))) =
          ∑ i : Fin r, Polynomial.C ((a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ q +
            γ ^ (q - 1) * a ⟨i.1 + 1, by omega⟩) * Polynomial.X ^ (q ^ (i.1 + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hne : i.1 + 1 ≠ r + 1 := by omega
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hmid2]
      ring

/-- For a 2-dimensional `F`-subspace `U ≤ K`, `∏_{u ∈ U \ {0}} u` is a `(q - 1)`-th power. -/
private lemma prod_nonzero_subspace_r2_is_q_sub_one_pow (U : Submodule F K)
    (hU : Module.finrank F U = 2) :
    ∃ w : K, w ≠ 0 ∧
      (∏ u ∈ (U : Set K).toFinset.erase 0, u) = w ^ (Fintype.card F - 1) := by
  classical
  set q := Fintype.card F
  let e : Module.Basis (Fin 2) F U := Module.finBasisOfFinrankEq F U hU
  set e₁ : K := (e 0 : K)
  set e₂ : K := (e 1 : K)
  have hind : ∀ c₁ c₂ : F, algebraMap F K c₁ * e₁ + algebraMap F K c₂ * e₂ = 0 →
      c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hsum : (∑ i : Fin 2, (![c₁, c₂] i) • e i) = 0 := by
      apply Subtype.ext
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
        SetLike.val_smul, Algebra.smul_def, Submodule.coe_zero]
      exact h0
    have hall := Fintype.linearIndependent_iff.mp e.linearIndependent _ hsum
    exact ⟨hall 0, hall 1⟩
  have he₂0 : e₂ ≠ 0 := by
    intro h0; have := (hind 0 1 (by simp [h0])).2; exact one_ne_zero this
  have hline_ne0 : ∀ d : F, e₁ + algebraMap F K d * e₂ ≠ 0 := by
    intro d h0
    have := (hind 1 d (by simpa using h0)).1
    exact one_ne_zero this
  -- Product of all nonzero elements of `F` is `1` in char 2.
  have hprod_Fstar : (∏ c ∈ (Finset.univ : Finset F).erase 0, algebraMap F K c) = 1 := by
    rw [← map_prod]
    have h1 : (∏ c ∈ (Finset.univ : Finset F).erase 0, c) = ∏ u : Fˣ, (u : F) := by
      refine Finset.prod_bij (fun c hc => Units.mk0 c (Finset.mem_erase.mp hc).1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab; exact congrArg Units.val hab
      · intro u _; exact ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
      · intro _ _; rfl
    have h2 : (∏ u : Fˣ, (u : F)) = ((∏ u : Fˣ, u : Fˣ) : F) :=
      (map_prod (Units.coeHom F) (fun u : Fˣ => u) Finset.univ).symm
    rw [h1, h2, FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one,
      map_neg, map_one, neg_eq_self_K F]
  set Fstar : Finset F := (Finset.univ : Finset F).erase 0
  have hFstar_card : Fstar.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  set S₁ : Finset K := Fstar.image (fun c : F => algebraMap F K c * e₂)
  set S₂ : Finset K := (Fstar ×ˢ (Finset.univ : Finset F)).image
    (fun p : F × F => algebraMap F K p.1 * (e₁ + algebraMap F K p.2 * e₂))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨⟨c', d⟩, hp, heq⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Fstar, Finset.mem_erase] at hp
    have h0 : algebraMap F K c' * e₁ + algebraMap F K (c' * d + c) * e₂ = 0 := by
      rw [map_add, map_mul, add_mul, mul_assoc]
      calc algebraMap F K c' * e₁ + (algebraMap F K c' * (algebraMap F K d * e₂) +
              algebraMap F K c * e₂)
          = algebraMap F K c' * (e₁ + algebraMap F K d * e₂) + algebraMap F K c * e₂ := by ring
        _ = 0 := by rw [heq, add_self_K F]
    exact hp (hind c' (c' * d + c) h0).1
  have hunion : (U : Set K).toFinset.erase 0 = S₁ ∪ S₂ := by
    ext x
    simp only [Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe, Finset.mem_union,
      S₁, S₂, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Fstar]
    constructor
    · rintro ⟨hx0, hxU⟩
      let coords := e.repr ⟨x, hxU⟩
      have hx_eq : x = algebraMap F K (coords 0) * e₁ + algebraMap F K (coords 1) * e₂ := by
        have h := congrArg Subtype.val (e.sum_repr ⟨x, hxU⟩).symm
        simpa only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, Algebra.smul_def] using h
      by_cases hc0 : coords 0 = 0
      · left
        have hc1 : coords 1 ≠ 0 := by
          intro h1; apply hx0; rw [hx_eq, hc0, h1]; simp
        exact ⟨coords 1, hc1, by rw [hx_eq, hc0, map_zero, zero_mul, zero_add]⟩
      · right
        refine ⟨(coords 0, (coords 0)⁻¹ * coords 1), hc0, ?_⟩
        rw [hx_eq, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ hc0]
    · rintro (⟨c, hc0, rfl⟩ | ⟨⟨c, d⟩, hc0, rfl⟩)
      · refine ⟨mul_ne_zero (by intro h; exact hc0 (FaithfulSMul.algebraMap_injective F K (h.trans (map_zero _).symm))) he₂0, ?_⟩
        rw [← Algebra.smul_def]; exact Submodule.smul_mem U c (e 1).2
      · refine ⟨mul_ne_zero (by intro h; exact hc0 (FaithfulSMul.algebraMap_injective F K (h.trans (map_zero _).symm))) (hline_ne0 d), ?_⟩
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem U c (Submodule.add_mem U (e 0).2 (by rw [← Algebra.smul_def]; exact Submodule.smul_mem U d (e 1).2))
  have hprod_S₁ : (∏ u ∈ S₁, u) = e₂ ^ (q - 1) := by
    rw [Finset.prod_image]
    · rw [Finset.prod_mul_distrib, hprod_Fstar, one_mul, Finset.prod_const, hFstar_card]
    · intro a _ b _ hab
      dsimp only at hab
      have hsub : algebraMap F K (a + b) * e₂ = 0 := by
        rw [map_add, add_mul, hab, add_self_K F]
      have h0 := (mul_eq_zero.mp hsub).resolve_right he₂0
      rw [map_add] at h0
      exact FaithfulSMul.algebraMap_injective F K ((add_eq_zero_iff_eq_K F _ _).mp h0)
  have hprod_S₂ : (∏ u ∈ S₂, u) = (∏ d : F, (e₁ + algebraMap F K d * e₂)) ^ (q - 1) := by
    rw [Finset.prod_image]
    · rw [Finset.prod_product, Finset.prod_comm]
      have hinner : ∀ d : F,
          (∏ c ∈ Fstar, algebraMap F K c * (e₁ + algebraMap F K d * e₂)) =
            (e₁ + algebraMap F K d * e₂) ^ (q - 1) := by
        intro d
        rw [Finset.prod_mul_distrib, hprod_Fstar, one_mul, Finset.prod_const, hFstar_card]
      simp_rw [hinner, Finset.prod_pow]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, Fstar,
        Finset.mem_erase] at hp₁ hp₂
      dsimp only at heq
      have h0 : algebraMap F K (p₁.1 + p₂.1) * e₁ +
          algebraMap F K (p₁.1 * p₁.2 + p₂.1 * p₂.2) * e₂ = 0 := by
        rw [map_add, map_add, map_mul, map_mul]
        calc _ = algebraMap F K p₁.1 * (e₁ + algebraMap F K p₁.2 * e₂) +
                algebraMap F K p₂.1 * (e₁ + algebraMap F K p₂.2 * e₂) := by ring
          _ = 0 := by rw [heq, add_self_K F]
      have ⟨h1, h2⟩ := hind _ _ h0
      have hc : p₁.1 = p₂.1 := by
        have h' : algebraMap F K p₁.1 + algebraMap F K p₂.1 = 0 := by rw [← map_add, h1, map_zero]
        exact FaithfulSMul.algebraMap_injective F K ((add_eq_zero_iff_eq_K F _ _).mp h')
      have hd : p₁.2 = p₂.2 := by
        rw [hc, ← mul_add] at h2
        have h2' := (mul_eq_zero.mp h2).resolve_left hp₂
        have h' : algebraMap F K p₁.2 + algebraMap F K p₂.2 = 0 := by rw [← map_add, h2', map_zero]
        exact FaithfulSMul.algebraMap_injective F K ((add_eq_zero_iff_eq_K F _ _).mp h')
      exact Prod.ext hc hd
  refine ⟨e₂ * ∏ d : F, (e₁ + algebraMap F K d * e₂),
    mul_ne_zero he₂0 (Finset.prod_ne_zero_iff.mpr (fun d _ => hline_ne0 d)), ?_⟩
  rw [hunion, Finset.prod_union hdisj, hprod_S₁, hprod_S₂, mul_pow]

/-! ### Theorem 11 (`subspace` in arXiv:2612.46533) -/

set_option maxHeartbeats 800000 in
/-- Theorem 11 (`subspace` in arXiv:2612.46533):
`π(U)` is an `r`-dimensional `F`-subspace iff `r = 0`, or (`3 ∣ n` and `U = lam * ker T`),
or (`r` is an odd divisor of `n` and `U = lam * F_{q^r}`). -/
lemma pi_image_subspace_iff_proof (U : Submodule F K) :
    (∃ V : Submodule F K,
      Module.finrank F V = Module.finrank F U ∧
      (fun u : K => (u ^ (Fintype.card F + 1))⁻¹) '' (U : Set K) = (V : Set K)) ↔
      Module.finrank F U = 0 ∨
      (3 ∣ Module.finrank F K ∧
        ∃ lam : K, lam ≠ 0 ∧
          (U : Set K) =
            {v : K | ∃ u : K, u + u ^ Fintype.card F + u ^ (Fintype.card F ^ 2) = 0 ∧ v = lam * u}) ∨
      (Odd (Module.finrank F U) ∧ Module.finrank F U ∣ Module.finrank F K ∧
        ∃ lam : K, lam ≠ 0 ∧
          (U : Set K) =
            {v : K | ∃ u : K, u ^ (Fintype.card F ^ Module.finrank F U) = u ∧ v = lam * u}) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set r := Module.finrank F U
  have hq1 : 1 < q := one_lt_card_F (F := F)
  have hqpos : 0 < q := card_F_pos (F := F)
  constructor
  · -- Direction (→): assume `π '' U = V` with `finrank V = finrank U = r`.
    rintro ⟨V, hdimV, himg⟩
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    by_cases hr1 : r = 1
    · right; right
      refine ⟨by rw [hr1]; exact odd_one, by rw [hr1]; exact one_dvd n, ?_⟩
      have hU_ne : U ≠ ⊥ := by intro h; dsimp only [r] at hr1; rw [h, finrank_bot] at hr1; omega
      obtain ⟨lam, hlamU, hlam0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      refine ⟨lam, hlam0, ?_⟩
      have hspan_eq : Submodule.span F ({lam} : Set K) = U := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hlamU
        · rw [finrank_span_singleton hlam0]; exact hr1.symm
      ext v
      simp only [SetLike.mem_coe, ← hspan_eq, Submodule.mem_span_singleton, Set.mem_ofPred_eq,
        hr1, pow_one]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨algebraMap F K c, by simpa using pow_q_algebraMap (F := F) 1 c, by rw [Algebra.smul_def, mul_comm]⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨c, rfl⟩ := (mem_subF_one_iff (F := F) (K := K) u).mp (by rw [mem_subF, pow_one]; exact hu)
        exact ⟨c, by rw [Algebra.smul_def, mul_comm]⟩
    -- Now `r ≥ 2`.
    have hr2 : 2 ≤ r := by omega
    obtain ⟨a, ha0, har, hF_eq⟩ := vanishingPoly_qLinear U
    obtain ⟨b, hb0, hbr, hG_eq⟩ := vanishingPoly_qLinear V
    -- Reindex `b` to `Fin (r + 1)` using `hdimV : Module.finrank F V = r`.
    let b' : Fin (r + 1) → K := fun i => b ⟨i.1, by omega⟩
    have hb'0 : b' 0 ≠ 0 := hb0
    have hb'r : b' ⟨r, Nat.lt_succ_self r⟩ = 1 := by
      dsimp only [b']; convert hbr using 2; exact Fin.ext hdimV.symm
    have hG_eq' : (∏ v ∈ (V : Set K).toFinset, (Polynomial.X + Polynomial.C v)) =
        ∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ (q ^ i.1) := by
      rw [hG_eq]
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
    set Fp : Polynomial K := ∏ u ∈ (U : Set K).toFinset, (Polynomial.X + Polynomial.C u)
    set Gp : Polynomial K := ∏ v ∈ (V : Set K).toFinset, (Polynomial.X + Polynomial.C v)
    -- Define `L₀` (even `i`) and `L₁` (odd `i`).
    set L₀ : Polynomial K :=
      ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1),
        Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))
    set L₁ : Polynomial K :=
      ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1),
        Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1))
    -- Arithmetic helpers for exact divisions in `L₀`, `L₁`, and `RHS`.
    have hdiv_even : ∀ k : ℕ, (q ^ 2 - 1) ∣ (q ^ (2 * k) - 1) := by
      intro k
      have h := pow_sub_one_dvd_pow_sub_one (a := q ^ 2) (m := 1) (t := k) (by nlinarith)
      simpa [pow_mul] using h
    have hmul_even : ∀ i : ℕ, Even i →
        ((q ^ i - 1) / (q ^ 2 - 1)) * (q ^ 2 - 1) + 1 = q ^ i := by
      intro i ⟨k, hk⟩
      have hi : i = 2 * k := by omega
      rw [hi, Nat.div_mul_cancel (hdiv_even k), Nat.sub_add_cancel (Nat.one_le_pow _ _ hqpos)]
    have hmul_odd : ∀ i : ℕ, Odd i →
        ((q ^ i - q) / (q ^ 2 - 1)) * (q ^ 2 - 1) + q = q ^ i := by
      intro i ⟨k, hk⟩
      have hfac : q ^ i - q = q * (q ^ (2 * k) - 1) := by
        rw [hk, pow_succ, Nat.mul_sub_left_distrib, mul_one, mul_comm]
      have hdvd : (q ^ 2 - 1) ∣ (q ^ i - q) := by
        rw [hfac]; exact dvd_mul_of_dvd_right (hdiv_even k) q
      have hle : q ≤ q ^ i := by
        have : q ^ 1 ≤ q ^ i := Nat.pow_le_pow_right hqpos (by omega)
        simpa using this
      rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hle]
    have hdiv_sub1 : ∀ i ≤ r, (q - 1) ∣ (q ^ r - q ^ i) := by
      intro i hir
      have hfac : q ^ r - q ^ i = q ^ i * (q ^ (r - i) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hir]
      rw [hfac]
      have h := pow_sub_one_dvd_pow_sub_one (a := q) (m := 1) (t := r - i) (by omega)
      simp only [pow_one, one_mul] at h
      exact dvd_mul_of_dvd_right h (q ^ i)
    have hmul_sub1 : ∀ i ≤ r, ((q ^ r - q ^ i) / (q - 1)) * (q - 1) = q ^ r - q ^ i :=
      fun i hir => Nat.div_mul_cancel (hdiv_sub1 i hir)
    -- Key polynomial identity (1): `L₀^(q+1) + X * L₁^(q+1) = C (b' 0)⁻¹ * ∑_{i=0}^r C (b' i) * X^((q^r - q^i)/(q-1))`.
    set LHS : Polynomial K := L₀ ^ (q + 1) + Polynomial.X * L₁ ^ (q + 1)
    set RHS : Polynomial K :=
      Polynomial.C (b' 0)⁻¹ *
        ∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))
    -- Prove `LHS = RHS` by composing with `X^(q-1)` and comparing monic degree `q^r - 1` polynomials on `q^r - 1` roots!
    have hLHS_eq_RHS : LHS = RHS := by
      set LHS' : Polynomial K := LHS.comp (Polynomial.X ^ (q - 1))
      set RHS' : Polynomial K := RHS.comp (Polynomial.X ^ (q - 1))
      -- Helper: `F(x) = x * L₀(x^(q^2 - 1)) + x^q * L₁(x^(q^2 - 1))`.
      have hF_decomp : ∀ u : K, Fp.eval u =
          u * L₀.eval (u ^ (q ^ 2 - 1)) + u ^ q * L₁.eval (u ^ (q ^ 2 - 1)) := by
        intro u
        rw [hF_eq]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, L₀, L₁, Finset.mul_sum]
        have hpart : (Finset.univ : Finset (Fin (r + 1))) =
            (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1) ∪
            (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact Nat.even_or_odd i.1
        have hdisj : Disjoint
            ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1))
            ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1)) := by
          rw [Finset.disjoint_filter]
          intro i _ hev hodd; exact Nat.not_odd_iff_even.mpr hev hodd
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          have hev : Even i.1 := (Finset.mem_filter.mp hi).2
          rw [← pow_mul, mul_comm (q ^ 2 - 1), ← mul_assoc, mul_comm u (a i), mul_assoc,
            ← pow_succ', show ((q ^ i.1 - 1) / (q ^ 2 - 1)) * (q ^ 2 - 1) + 1 = q ^ i.1 from
              hmul_even i.1 hev]
        · apply Finset.sum_congr rfl
          intro i hi
          have hodd : Odd i.1 := (Finset.mem_filter.mp hi).2
          rw [← pow_mul, mul_comm (q ^ 2 - 1), ← mul_assoc, mul_comm (u ^ q) (a i), mul_assoc,
            ← pow_add, add_comm q, hmul_odd i.1 hodd]
      -- Compute `RHS'` explicitly: `C (b' 0)⁻¹ * ∑ i, C (b' i) * X^(q^r - q^i)`.
      have hRHS'_eq : RHS' = Polynomial.C (b' 0)⁻¹ *
          ∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ (q ^ r - q ^ i.1) := by
        simp only [RHS', RHS, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sum_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← pow_mul, mul_comm (q - 1), hmul_sub1 i.1 (Nat.lt_succ_iff.mp i.2)]
      -- Show `RHS'` is monic of degree `q^r - 1`.
      have hRHS'_deg : RHS'.natDegree = q ^ r - 1 ∧ RHS'.Monic := by
        rw [hRHS'_eq]
        set S : Polynomial K := ∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ (q ^ r - q ^ i.1)
        have hS_split : S = Polynomial.C (b' 0) * Polynomial.X ^ (q ^ r - 1) +
            ∑ i : Fin r, Polynomial.C (b' i.succ) * Polynomial.X ^ (q ^ r - q ^ (i.1 + 1)) := by
          simp only [S, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ]
        have htail_lt : (∑ i : Fin r, Polynomial.C (b' i.succ) * Polynomial.X ^ (q ^ r - q ^ (i.1 + 1))).natDegree <
            q ^ r - 1 := by
          apply natDegree_sum_lt_of_forall_lt _ _ (by
            have hle := Nat.pow_le_pow_right hqpos (show 1 ≤ r by omega); simp only [pow_one] at hle; omega)
          intro i _
          apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
          have h1 : 1 < q ^ (i.1 + 1) := by
            have hle := Nat.pow_le_pow_right hqpos (show 1 ≤ i.1 + 1 by omega); simp only [pow_one] at hle; omega
          have h2 : q ^ (i.1 + 1) ≤ q ^ r := Nat.pow_le_pow_right hqpos (by omega)
          omega
        have hlead_deg : (Polynomial.C (b' 0) * Polynomial.X ^ (q ^ r - 1)).natDegree = q ^ r - 1 :=
          Polynomial.natDegree_C_mul_X_pow (q ^ r - 1) (b' 0) hb'0
        have hS_deg : S.natDegree = q ^ r - 1 := by
          rw [hS_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hlead_deg]; exact htail_lt), hlead_deg]
        have hS_lc : S.leadingCoeff = b' 0 := by
          rw [Polynomial.leadingCoeff, hS_deg, hS_split, Polynomial.coeff_add,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
            Polynomial.coeff_eq_zero_of_natDegree_lt htail_lt, add_zero]
        have hdeg : (Polynomial.C (b' 0)⁻¹ * S).natDegree = q ^ r - 1 := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero hb'0), hS_deg]
        refine ⟨hdeg, ?_⟩
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_C_mul, ← hS_deg, ← Polynomial.leadingCoeff, hS_lc, inv_mul_cancel₀ hb'0]
      -- Show `LHS` is monic of degree `(q^r - 1) / (q - 1)`, hence `LHS'` is monic of degree `q^r - 1`.
      have hLHS_deg_monic : LHS.natDegree = (q ^ r - 1) / (q - 1) ∧ LHS.Monic := by
        have hL₀_deg_le : ∀ i : Fin (r + 1), Even i.1 →
            (Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))).natDegree ≤
              (q ^ i.1 - 1) / (q ^ 2 - 1) :=
          fun i _ => Polynomial.natDegree_C_mul_X_pow_le _ _
        have hL₁_deg_le : ∀ i : Fin (r + 1), Odd i.1 →
            (Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1))).natDegree ≤
              (q ^ i.1 - q) / (q ^ 2 - 1) :=
          fun i _ => Polynomial.natDegree_C_mul_X_pow_le _ _
        have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          have : q ^ 2 = (q - 1) * (q + 1) + 1 := by
            zify [show 1 ≤ q by omega]; ring
          omega
        rcases Nat.even_or_odd r with hr_ev | hr_odd
        · -- `r` even: `L₀` is monic of degree `(q^r - 1)/(q^2 - 1)`, and `deg (X * L₁^(q+1)) < deg (L₀^(q+1))`.
          set d₀ := (q ^ r - 1) / (q ^ 2 - 1)
          have hr_mem : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ∈
              (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1) := by
            simp [hr_ev]
          have hL₀_split : L₀ = Polynomial.X ^ d₀ +
              ∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1)).erase ⟨r, Nat.lt_succ_self r⟩,
                Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1)) := by
            change (∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1),
              Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))) = _
            rw [← Finset.add_sum_erase _ _ hr_mem, har, map_one, one_mul]
          have hL₀_tail_lt : (∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i : Fin (r + 1) => Even i.1)).erase ⟨r, Nat.lt_succ_self r⟩,
                Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))).natDegree < d₀ := by
            have hd₀_pos : 0 < d₀ := by
              have hle : q ^ 2 ≤ q ^ r := Nat.pow_le_pow_right hqpos hr2
              have hq2 : 4 ≤ q ^ 2 := by nlinarith
              exact Nat.div_pos (Nat.sub_le_sub_right hle 1) (by omega)
            apply natDegree_sum_lt_of_forall_lt _ _ hd₀_pos
            intro i hi
            have hi_ne : i ≠ ⟨r, Nat.lt_succ_self r⟩ := (Finset.mem_erase.mp hi).1
            have hi_lt : i.1 < r := by
              have h2 := i.2; by_contra hge; exact hi_ne (Fin.ext (by dsimp; omega))
            have hi_ev : Even i.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            apply lt_of_le_of_lt (hL₀_deg_le i hi_ev)
            have hlt1 : q ^ i.1 < q ^ r := Nat.pow_lt_pow_right hq1 hi_lt
            have he1 := hmul_even i.1 hi_ev
            have he2 := hmul_even r hr_ev
            have h1i : 1 ≤ q ^ i.1 := Nat.one_le_pow _ _ hqpos
            dsimp only [d₀]
            by_contra hge; push Not at hge
            have hmul_le := Nat.mul_le_mul_right (q ^ 2 - 1) hge
            omega
          have hL₀_deg : L₀.natDegree = d₀ := by
            rw [hL₀_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hL₀_tail_lt),
              Polynomial.natDegree_X_pow]
          have hL₀_monic : L₀.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hL₀_deg, hL₀_split,
              Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
              Polynomial.coeff_eq_zero_of_natDegree_lt hL₀_tail_lt, add_zero]
          have hL₀pow_deg : (L₀ ^ (q + 1)).natDegree = (q ^ r - 1) / (q - 1) := by
            rw [hL₀_monic.natDegree_pow, hL₀_deg]
            have h1 : d₀ * (q ^ 2 - 1) = q ^ r - 1 := by
              have := hmul_even r hr_ev; dsimp only [d₀]; omega
            have h2 := hmul_sub1 0 (Nat.zero_le r)
            simp only [pow_zero] at h2
            have hqsub_pos : 0 < q - 1 := by omega
            apply Nat.eq_of_mul_eq_mul_right hqsub_pos
            calc (q + 1) * d₀ * (q - 1)
                = d₀ * ((q - 1) * (q + 1)) := by ring
              _ = d₀ * (q ^ 2 - 1) := by rw [← hq2_sub]
              _ = q ^ r - 1 := h1
              _ = (q ^ r - 1) / (q - 1) * (q - 1) := h2.symm
          have hL₀pow_monic : (L₀ ^ (q + 1)).Monic := hL₀_monic.pow (q + 1)
          have hL₁_deg_bound : L₁.natDegree * (q + 1) + 1 < (q ^ r - 1) / (q - 1) := by
            have hL₁_le : L₁.natDegree ≤ (q ^ (r - 1) - q) / (q ^ 2 - 1) := by
              apply natDegree_sum_le_of_forall_le
              intro i hi
              have hi_odd : Odd i.1 := (Finset.mem_filter.mp hi).2
              have hi_le : i.1 ≤ r - 1 := by
                have := i.2
                have hne : i.1 ≠ r := by intro h; rw [h] at hi_odd; exact Nat.not_odd_iff_even.mpr hr_ev hi_odd
                omega
              apply le_trans (hL₁_deg_le i hi_odd)
              exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right hqpos hi_le) q)
            have hqsub_pos : 0 < q - 1 := by omega
            have hmul1 : ((q ^ (r - 1) - q) / (q ^ 2 - 1)) * (q ^ 2 - 1) ≤ q ^ (r - 1) - q :=
              Nat.div_mul_le_self _ _
            have hmul2 := hmul_sub1 0 (Nat.zero_le r)
            simp only [pow_zero] at hmul2
            have hpow_lt : q ^ (r - 1) < q ^ r := Nat.pow_lt_pow_right hq1 (by omega)
            have hle_q : q ≤ q ^ (r - 1) := by
              have := Nat.pow_le_pow_right hqpos (show 1 ≤ r - 1 by omega); simpa using this
            have hstep : (L₁.natDegree * (q + 1) + 1) * (q - 1) < (q ^ r - 1) / (q - 1) * (q - 1) := by
              have hm : L₁.natDegree * (q + 1) * (q - 1) ≤ q ^ (r - 1) - q := by
                calc L₁.natDegree * (q + 1) * (q - 1)
                    = L₁.natDegree * ((q - 1) * (q + 1)) := by ring
                  _ = L₁.natDegree * (q ^ 2 - 1) := by rw [← hq2_sub]
                  _ ≤ ((q ^ (r - 1) - q) / (q ^ 2 - 1)) * (q ^ 2 - 1) :=
                      Nat.mul_le_mul_right _ hL₁_le
                  _ ≤ q ^ (r - 1) - q := hmul1
              rw [add_mul, one_mul, hmul2]; omega
            exact lt_of_mul_lt_mul_right hstep (Nat.zero_le _)
          have hterm2_lt : (Polynomial.X * L₁ ^ (q + 1)).natDegree < (L₀ ^ (q + 1)).natDegree := by
            rw [hL₀pow_deg]
            have h1 : (Polynomial.X * L₁ ^ (q + 1)).natDegree ≤ 1 + (q + 1) * L₁.natDegree := by
              calc (Polynomial.X * L₁ ^ (q + 1)).natDegree
                  ≤ Polynomial.X.natDegree + (L₁ ^ (q + 1)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + (q + 1) * L₁.natDegree := by
                    rw [Polynomial.natDegree_X]; exact Nat.add_le_add_left (Polynomial.natDegree_pow_le) 1
            rw [mul_comm (q + 1)] at h1; omega
          refine ⟨?_, ?_⟩
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hterm2_lt, hL₀pow_deg]
          · rw [Polynomial.Monic, Polynomial.leadingCoeff,
              Polynomial.natDegree_add_eq_left_of_natDegree_lt hterm2_lt,
              Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hterm2_lt, add_zero]
            exact hL₀pow_monic.leadingCoeff
        · -- `r` odd: `L₁` is monic of degree `(q^r - q)/(q^2 - 1)`, and `deg (L₀^(q+1)) < deg (X * L₁^(q+1))`.
          set d₁ := (q ^ r - q) / (q ^ 2 - 1)
          have hr_mem : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ∈
              (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1) := by
            simp [hr_odd]
          have hL₁_split : L₁ = Polynomial.X ^ d₁ +
              ∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1)).erase ⟨r, Nat.lt_succ_self r⟩,
                Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1)) := by
            change (∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1),
              Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1))) = _
            rw [← Finset.add_sum_erase _ _ hr_mem, har, map_one, one_mul]
          have hr3 : 3 ≤ r := by
            rcases hr_odd with ⟨m, hm⟩; omega
          have hL₁_tail_lt : (∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i : Fin (r + 1) => Odd i.1)).erase ⟨r, Nat.lt_succ_self r⟩,
                Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1))).natDegree < d₁ := by
            have hd₁_pos : 0 < d₁ := by
              have h3 : q ^ 3 ≤ q ^ r := Nat.pow_le_pow_right hqpos hr3
              have hq2 : 4 ≤ q ^ 2 := by nlinarith
              have hq3_ge : q ^ 2 + q ≤ q ^ 3 := by
                have : q ^ 3 = q * q ^ 2 := by ring
                nlinarith
              exact Nat.div_pos (by omega) (by omega)
            apply natDegree_sum_lt_of_forall_lt _ _ hd₁_pos
            intro i hi
            have hi_ne : i ≠ ⟨r, Nat.lt_succ_self r⟩ := (Finset.mem_erase.mp hi).1
            have hi_lt : i.1 < r := by
              have h2 := i.2; by_contra hge; exact hi_ne (Fin.ext (by dsimp; omega))
            have hi_odd : Odd i.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            apply lt_of_le_of_lt (hL₁_deg_le i hi_odd)
            have hlt1 : q ^ i.1 < q ^ r := Nat.pow_lt_pow_right hq1 hi_lt
            have ho1 := hmul_odd i.1 hi_odd
            have ho2 := hmul_odd r hr_odd
            have hqi : q ≤ q ^ i.1 := by
              have hi1 : 1 ≤ i.1 := by rcases hi_odd with ⟨m, hm⟩; omega
              simpa using Nat.pow_le_pow_right hqpos hi1
            dsimp only [d₁]
            by_contra hge; push Not at hge
            have hmul_le := Nat.mul_le_mul_right (q ^ 2 - 1) hge
            omega
          have hL₁_deg : L₁.natDegree = d₁ := by
            rw [hL₁_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hL₁_tail_lt),
              Polynomial.natDegree_X_pow]
          have hL₁_monic : L₁.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hL₁_deg, hL₁_split,
              Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
              Polynomial.coeff_eq_zero_of_natDegree_lt hL₁_tail_lt, add_zero]
          have hterm2_monic : (Polynomial.X * L₁ ^ (q + 1)).Monic :=
            Polynomial.monic_X.mul (hL₁_monic.pow (q + 1))
          have hterm2_deg : (Polynomial.X * L₁ ^ (q + 1)).natDegree = (q ^ r - 1) / (q - 1) := by
            rw [Polynomial.natDegree_X_mul (hL₁_monic.pow (q + 1)).ne_zero,
              hL₁_monic.natDegree_pow, hL₁_deg]
            have h1 : d₁ * (q ^ 2 - 1) = q ^ r - q := by
              have := hmul_odd r hr_odd; dsimp only [d₁]; omega
            have h2 := hmul_sub1 0 (Nat.zero_le r)
            simp only [pow_zero] at h2
            have hqsub_pos : 0 < q - 1 := by omega
            have hq_le : q ≤ q ^ r := by simpa using Nat.pow_le_pow_right hqpos (show 1 ≤ r by omega)
            apply Nat.eq_of_mul_eq_mul_right hqsub_pos
            rw [h2, add_mul, one_mul]
            have h1' : (q + 1) * d₁ * (q - 1) = q ^ r - q := by
              calc (q + 1) * d₁ * (q - 1)
                  = d₁ * ((q - 1) * (q + 1)) := by ring
                _ = d₁ * (q ^ 2 - 1) := by rw [← hq2_sub]
                _ = q ^ r - q := h1
            rw [h1']; omega
          have hL₀_deg_bound : (q + 1) * L₀.natDegree < (q ^ r - 1) / (q - 1) := by
            have hL₀_le : L₀.natDegree ≤ (q ^ (r - 1) - 1) / (q ^ 2 - 1) := by
              apply natDegree_sum_le_of_forall_le
              intro i hi
              have hi_ev : Even i.1 := (Finset.mem_filter.mp hi).2
              have hi_le : i.1 ≤ r - 1 := by
                have := i.2
                have hne : i.1 ≠ r := by intro h; rw [h] at hi_ev; exact Nat.not_odd_iff_even.mpr hi_ev hr_odd
                omega
              apply le_trans (hL₀_deg_le i hi_ev)
              exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right hqpos hi_le) 1)
            have hqsub_pos : 0 < q - 1 := by omega
            have hmul1 : ((q ^ (r - 1) - 1) / (q ^ 2 - 1)) * (q ^ 2 - 1) ≤ q ^ (r - 1) - 1 :=
              Nat.div_mul_le_self _ _
            have hmul2 := hmul_sub1 0 (Nat.zero_le r)
            simp only [pow_zero] at hmul2
            have hpow_lt : q ^ (r - 1) < q ^ r := Nat.pow_lt_pow_right hq1 (by omega)
            have h1_le : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ hqpos
            have hstep : (q + 1) * L₀.natDegree * (q - 1) < (q ^ r - 1) / (q - 1) * (q - 1) := by
              have hm : (q + 1) * L₀.natDegree * (q - 1) ≤ q ^ (r - 1) - 1 := by
                calc (q + 1) * L₀.natDegree * (q - 1)
                    = L₀.natDegree * ((q - 1) * (q + 1)) := by ring
                  _ = L₀.natDegree * (q ^ 2 - 1) := by rw [← hq2_sub]
                  _ ≤ ((q ^ (r - 1) - 1) / (q ^ 2 - 1)) * (q ^ 2 - 1) :=
                      Nat.mul_le_mul_right _ hL₀_le
                  _ ≤ q ^ (r - 1) - 1 := hmul1
              rw [hmul2]; omega
            exact lt_of_mul_lt_mul_right hstep (Nat.zero_le _)
          have hterm1_lt : (L₀ ^ (q + 1)).natDegree < (Polynomial.X * L₁ ^ (q + 1)).natDegree := by
            rw [hterm2_deg]
            exact lt_of_le_of_lt Polynomial.natDegree_pow_le hL₀_deg_bound
          refine ⟨?_, ?_⟩
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hterm1_lt, hterm2_deg]
          · rw [Polynomial.Monic, Polynomial.leadingCoeff,
              Polynomial.natDegree_add_eq_right_of_natDegree_lt hterm1_lt,
              Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hterm1_lt, zero_add]
            exact hterm2_monic.leadingCoeff
      have hLHS'_deg : LHS'.natDegree = q ^ r - 1 ∧ LHS'.Monic := by
        have hXq1_monic : (Polynomial.X ^ (q - 1) : Polynomial K).Monic := Polynomial.monic_X_pow _
        have hXq1_deg : (Polynomial.X ^ (q - 1) : Polynomial K).natDegree = q - 1 :=
          Polynomial.natDegree_X_pow _
        refine ⟨?_, ?_⟩
        · rw [Polynomial.natDegree_comp, hLHS_deg_monic.1, hXq1_deg]
          have h := hmul_sub1 0 (Nat.zero_le r)
          simpa using h
        · exact hLHS_deg_monic.2.comp hXq1_monic (by rw [hXq1_deg]; omega)
      -- Show `S_roots = {u^(q+1) | u ∈ U \ {0}}` has cardinality `q^r - 1` and every `z ∈ S_roots` is a root of `LHS' - RHS'`.
      have hcardU : (U : Set K).toFinset.card = q ^ r := by
        have h1 : Fintype.card U = q ^ r := by
          rw [Module.card_eq_pow_finrank (K := F) (V := U)]
        rw [Set.toFinset_card]; exact h1
      have hcardV : (V : Set K).toFinset.card = q ^ r := by
        have h1 : Fintype.card V = q ^ r := by
          rw [Module.card_eq_pow_finrank (K := F) (V := V), hdimV]
        rw [Set.toFinset_card]; exact h1
      -- `u ↦ (u^(q+1))⁻¹` is injective on `U` because `|π '' U| = |V| = |U|`.
      have hpi_inj : Set.InjOn (fun u : K => (u ^ (q + 1))⁻¹) (U : Set K) := by
        have hfin : ((U : Set K).toFinset.image (fun u : K => (u ^ (q + 1))⁻¹)) = (V : Set K).toFinset := by
          ext z; simp only [Finset.mem_image, Set.mem_toFinset, SetLike.mem_coe]
          change z ∈ (fun u : K => (u ^ (q + 1))⁻¹) '' (U : Set K) ↔ z ∈ (V : Set K)
          rw [himg]
        have hcard_img : ((U : Set K).toFinset.image (fun u : K => (u ^ (q + 1))⁻¹)).card =
            (U : Set K).toFinset.card := by
          rw [hfin, hcardV, hcardU]
        have hinj_fin := Finset.injOn_of_card_image_eq hcard_img
        intro x hx y hy hxy
        exact hinj_fin (Set.mem_toFinset.mpr hx) (Set.mem_toFinset.mpr hy) hxy
      set Ustar : Finset K := (U : Set K).toFinset.erase 0
      set S_roots : Finset K := Ustar.image (fun u : K => u ^ (q + 1))
      have hS_card : S_roots.card = q ^ r - 1 := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Submodule.zero_mem U)), hcardU]
        · intro x hx y hy hxy
          have hx' := Finset.mem_erase.mp hx
          have hy' := Finset.mem_erase.mp hy
          exact hpi_inj (Set.mem_toFinset.mp hx'.2) (Set.mem_toFinset.mp hy'.2)
            (congrArg Inv.inv hxy)
      have hLHS'_RHS' : LHS' = RHS' := by
        by_contra hne
        have hD_ne : LHS' - RHS' ≠ 0 := sub_ne_zero.mpr hne
        have hD_deg_lt : (LHS' - RHS').natDegree < q ^ r - 1 := by
          apply lt_of_le_of_ne
            (le_trans (Polynomial.natDegree_sub_le _ _) (by rw [hLHS'_deg.1, hRHS'_deg.1]; simp))
          intro heq
          have hlc : (LHS' - RHS').coeff (q ^ r - 1) = 0 := by
            rw [Polynomial.coeff_sub]
            have h1 : LHS'.coeff (q ^ r - 1) = 1 := by rw [← hLHS'_deg.1]; exact hLHS'_deg.2.leadingCoeff
            have h2 : RHS'.coeff (q ^ r - 1) = 1 := by rw [← hRHS'_deg.1]; exact hRHS'_deg.2.leadingCoeff
            rw [h1, h2, sub_self]
          exact (show (LHS' - RHS').coeff (q ^ r - 1) ≠ 0 by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne) hlc
        have hS_sub : S_roots ⊆ (LHS' - RHS').roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def,
            Polynomial.eval_sub, sub_eq_zero]
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
          have huU : u ∈ U := Set.mem_toFinset.mp (Finset.mem_erase.mp hu).2
          -- `LHS'.eval (u^(q+1)) = 0`
          have hL0 : LHS'.eval (u ^ (q + 1)) = 0 := by
            have hFu : Fp.eval u = 0 := by
              simp only [Fp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
              exact Finset.prod_eq_zero (Set.mem_toFinset.mpr huU) (add_self_K F u)
            rw [hF_decomp u] at hFu
            have hpow_eq : (u ^ (q + 1)) ^ (q - 1) = u ^ (q ^ 2 - 1) := by
              rw [← pow_mul]
              congr 1
              zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
            have h1 : L₀.eval (u ^ (q ^ 2 - 1)) + u ^ (q - 1) * L₁.eval (u ^ (q ^ 2 - 1)) = 0 := by
              apply mul_left_cancel₀ hu0
              rw [mul_zero, mul_add, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
              exact hFu
            have h2 : L₀.eval (u ^ (q ^ 2 - 1)) = u ^ (q - 1) * L₁.eval (u ^ (q ^ 2 - 1)) :=
              (add_eq_zero_iff_eq_K F _ _).mp h1
            have h3 := congrArg (· ^ (q + 1)) h2
            rw [mul_pow, ← pow_mul, mul_comm (q - 1), pow_mul, hpow_eq] at h3
            simp only [LHS', LHS, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X]
            rw [hpow_eq, h3, add_self_K F]
          -- `RHS'.eval (u^(q+1)) = 0`
          have hR0 : RHS'.eval (u ^ (q + 1)) = 0 := by
            have hpi_mem : (u ^ (q + 1))⁻¹ ∈ V := by
              have : (u ^ (q + 1))⁻¹ ∈ (V : Set K) := by rw [← himg]; exact ⟨u, huU, rfl⟩
              exact this
            have hGv : Gp.eval (u ^ (q + 1))⁻¹ = 0 := by
              simp only [Gp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
              exact Finset.prod_eq_zero (Set.mem_toFinset.mpr hpi_mem) (add_self_K F _)
            rw [hG_eq'] at hGv
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X] at hGv
            rw [hRHS'_eq]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
              Polynomial.eval_pow, Polynomial.eval_X]
            have hsum_eq : (∑ i : Fin (r + 1), b' i * (u ^ (q + 1)) ^ (q ^ r - q ^ i.1)) =
                (u ^ (q + 1)) ^ (q ^ r) * ∑ i : Fin (r + 1), b' i * ((u ^ (q + 1))⁻¹) ^ (q ^ i.1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              have hle : q ^ i.1 ≤ q ^ r := Nat.pow_le_pow_right hqpos (Nat.lt_succ_iff.mp i.2)
              have huq1 : u ^ (q + 1) ≠ 0 := pow_ne_zero _ hu0
              rw [inv_pow, ← mul_assoc, mul_comm ((u ^ (q + 1)) ^ (q ^ r)) (b' i), mul_assoc]
              congr 1
              apply mul_right_cancel₀ (pow_ne_zero (q ^ i.1) huq1)
              rw [← pow_add, Nat.sub_add_cancel hle, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ huq1), mul_one]
            rw [hsum_eq, hGv, mul_zero, mul_zero]
          rw [hL0, hR0]
        have hle := le_trans (Finset.card_le_card hS_sub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        omega
      -- Cancel `comp (X^(q-1))` since `q - 1 ≥ 1`: `(P.comp (X^k)).coeff (k * d) = P.coeff d`.
      have hcomp_inj : ∀ P Q : Polynomial K,
          P.comp (Polynomial.X ^ (q - 1)) = Q.comp (Polynomial.X ^ (q - 1)) → P = Q := by
        intro P Q hPQ
        have hk : 0 < q - 1 := by omega
        ext d
        have hcoeff : ∀ R : Polynomial K, (R.comp (Polynomial.X ^ (q - 1))).coeff ((q - 1) * d) = R.coeff d := by
          intro R
          rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
          simp only [← pow_mul, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single d]
          · simp
          · intro j _ hjd
            rw [ite_eq_right (by intro h; exact hjd (Nat.eq_of_mul_eq_mul_left hk h.symm))]
          · intro hd
            rw [Polynomial.notMem_support_iff.mp hd, ite_eq_left rfl]
        rw [← hcoeff P, ← hcoeff Q, hPQ]
      exact hcomp_inj LHS RHS hLHS'_RHS'
    -- Now split `r = 2` vs `r ≥ 3`!
    by_cases hr_eq2 : r = 2
    · -- Case `r = 2`: `3 ∣ n` and `U = lam * ker T`.
      right; left
      -- Express `L₀`, `L₁`, `RHS` explicitly for `r = 2`.
      have hL₀_2 : L₀ = Polynomial.C (a ⟨0, by omega⟩) + Polynomial.X := by
        have hfilt : (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1) =
            {⟨0, by omega⟩, ⟨2, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          constructor
          · intro hev; have := i.2; rcases hev with ⟨m, hm⟩; omega
          · rintro (h | h) <;> rw [h]; exact Even.zero; exact ⟨1, rfl⟩
        rw [show L₀ = ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1),
          Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1)) from rfl,
          hfilt, Finset.sum_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)]
        have har2 : a ⟨2, by omega⟩ = 1 := by
          convert har using 2; exact Fin.ext hr_eq2.symm
        have hq2pos : 0 < q ^ 2 - 1 := by
          have : 4 ≤ q ^ 2 := by nlinarith
          omega
        simp only [pow_zero, Nat.sub_self, Nat.zero_div, mul_one,
          Nat.div_self hq2pos, har2, map_one, one_mul, pow_one]
      have hL₁_2 : L₁ = Polynomial.C (a ⟨1, by omega⟩) := by
        have hfilt : (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1) =
            {⟨1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · intro hodd; have := i.2; rcases hodd with ⟨m, hm⟩; omega
          · intro h; rw [h]; exact odd_one
        rw [show L₁ = ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Odd i.1),
          Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - q) / (q ^ 2 - 1)) from rfl,
          hfilt, Finset.sum_singleton]
        simp only [pow_one, Nat.sub_self, Nat.zero_div, pow_zero, mul_one]
      -- Compute coeff of `X^1` on both sides of `LHS = RHS`:
      have hLHS_coeff1 : LHS.coeff 1 = a 0 ^ q + a ⟨1, by omega⟩ ^ (q + 1) := by
        show (L₀ ^ (q + 1) + Polynomial.X * L₁ ^ (q + 1)).coeff 1 = _
        have hq1_p := pow_q_add_poly (F := F) 1 (Polynomial.C (a ⟨0, by omega⟩)) Polynomial.X
        simp only [pow_one] at hq1_p
        rw [hL₀_2, hL₁_2, pow_succ', hq1_p, ← map_pow, ← map_pow]
        have hexp : (Polynomial.C (a ⟨0, by omega⟩) + Polynomial.X) *
            (Polynomial.C (a ⟨0, by omega⟩ ^ q) + Polynomial.X ^ q) +
            Polynomial.X * Polynomial.C (a ⟨1, by omega⟩ ^ (q + 1)) =
            Polynomial.C (a ⟨0, by omega⟩ * a ⟨0, by omega⟩ ^ q) +
            Polynomial.C (a ⟨0, by omega⟩ ^ q + a ⟨1, by omega⟩ ^ (q + 1)) * Polynomial.X +
            Polynomial.C (a ⟨0, by omega⟩) * Polynomial.X ^ q + Polynomial.X ^ (q + 1) := by
          simp only [map_add, map_mul, pow_succ']; ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : (1 : ℕ) ≠ q),
          Polynomial.coeff_X_pow, ite_eq_right (by omega : (1 : ℕ) ≠ q + 1)]
        simp
      have hRHS_coeff1 : RHS.coeff 1 = 0 := by
        show (Polynomial.C (b' 0)⁻¹ *
          ∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))).coeff 1 = 0
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        have hsum0 : (∑ i : Fin (r + 1),
            (Polynomial.C (b' i) * Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))).coeff 1) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne1 : (q ^ r - q ^ i.1) / (q - 1) ≠ 1 := by
            have hmul := hmul_sub1 i.1 (Nat.lt_succ_iff.mp i.2)
            intro heq
            have hqr2 : q ^ r = q ^ 2 := by rw [hr_eq2]
            have hmul' : q ^ 2 - q ^ i.1 = q - 1 := by rw [← hqr2, ← hmul, heq, one_mul]
            rename' hmul' => hmul
            have hi := i.2
            have hi012 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
            have hq2_ge : 2 * q ≤ q ^ 2 := by nlinarith
            rcases hi012 with h | h | h <;> rw [h] at hmul
            · simp only [pow_zero] at hmul; omega
            · simp only [pow_one] at hmul; omega
            · simp only [Nat.sub_self] at hmul; omega
          rw [ite_eq_right hne1.symm]
        rw [hsum0, mul_zero]
      have ha1_eq : a ⟨1, by omega⟩ ^ (q + 1) = a 0 ^ q := by
        have h0 := hLHS_coeff1.symm.trans (congrArg (fun P => P.coeff 1) hLHS_eq_RHS |>.trans hRHS_coeff1)
        exact ((add_eq_zero_iff_eq_K F _ _).mp h0).symm
      -- Show `a 0 = ∏_{u ∈ U \ {0}} u = w^(q-1)`.
      have ha0_prod : a 0 = ∏ u ∈ (U : Set K).toFinset.erase 0, u := by
        have h1 : Fp.coeff 1 = a 0 := by
          rw [hF_eq, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro i _ hi0
            rw [Polynomial.coeff_C_mul_X_pow]
            have hne : q ^ i.1 ≠ 1 := by
              have : 1 < q ^ i.1 := by
                have hpos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
                exact lt_of_lt_of_le hq1 (by simpa using Nat.pow_le_pow_right hqpos hpos)
              omega
            rw [ite_eq_right hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [← h1]
        have hFp_split : Fp = Polynomial.X * ∏ u ∈ (U : Set K).toFinset.erase 0, (Polynomial.X + Polynomial.C u) := by
          show (∏ u ∈ (U : Set K).toFinset, (Polynomial.X + Polynomial.C u)) = _
          rw [← Finset.mul_prod_erase _ _ (Set.mem_toFinset.mpr (Submodule.zero_mem U)), map_zero, add_zero]
        rw [hFp_split, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      obtain ⟨w, hw0, hw_eq⟩ := prod_nonzero_subspace_r2_is_q_sub_one_pow U hr_eq2
      rw [← ha0_prod] at hw_eq
      -- Write `q = 2 * t`; then `t * (q - 1) = (t - 1) * (q + 1) + 1`, so `a 1 = μ^(q-1)`!
      obtain ⟨t, ht⟩ := card_F_even (F := F)
      have ht1 : 1 ≤ t := by omega
      have hbez : t * (q - 1) = (t - 1) * (q + 1) + 1 := by
        have hq2t : q = t + t := ht
        zify [show 1 ≤ q by omega, ht1] at hq2t ⊢; linarith
      set μ : K := a ⟨1, by omega⟩ ^ t * ((w ^ q)⁻¹) ^ (t - 1)
      have hμ_pow : μ ^ (q - 1) = a ⟨1, by omega⟩ := by
        have ha1_ne0 : a ⟨1, by omega⟩ ≠ 0 := by
          intro h0; rw [h0, zero_pow (by omega)] at ha1_eq
          exact pow_ne_zero q ha0 ha1_eq.symm
        calc μ ^ (q - 1)
            = a ⟨1, by omega⟩ ^ (t * (q - 1)) * (((w ^ q) ^ (q - 1))⁻¹) ^ (t - 1) := by
                rw [mul_pow, ← pow_mul (a ⟨1, by omega⟩), ← pow_mul (w ^ q)⁻¹,
                  mul_comm (t - 1) (q - 1), pow_mul (w ^ q)⁻¹, inv_pow]
          _ = a ⟨1, by omega⟩ ^ ((t - 1) * (q + 1) + 1) * ((a ⟨1, by omega⟩ ^ (q + 1))⁻¹) ^ (t - 1) := by
                rw [hbez, ← pow_mul, mul_comm q (q - 1), pow_mul, ← hw_eq, ← ha1_eq]
          _ = a ⟨1, by omega⟩ := by
                rw [pow_succ, mul_assoc, mul_comm (a ⟨1, by omega⟩), ← mul_assoc, mul_comm (t - 1), pow_mul,
                  ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ ha1_ne0), one_pow, one_mul]
      obtain ⟨lam, hlam_q⟩ := (pow_q_bijective (F := F) (K := K) 1).2 μ
      simp only [pow_one] at hlam_q
      have hlam0 : lam ≠ 0 := by
        intro h0
        rw [h0, zero_pow hqpos.ne'] at hlam_q
        rw [← hlam_q, zero_pow (by omega)] at hμ_pow
        rw [← hμ_pow, zero_pow (by omega)] at ha1_eq
        exact pow_ne_zero q ha0 ha1_eq.symm
      have ha1_lam : a ⟨1, by omega⟩ = lam ^ (q ^ 2 - q) := by
        rw [← hμ_pow, ← hlam_q, ← pow_mul]
        congr 1; zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith]; ring
      have ha0_lam : a 0 = lam ^ (q ^ 2 - 1) := by
        apply pow_q_injective (F := F) (K := K) 1
        simp only [pow_one]
        rw [← ha1_eq, ha1_lam, ← pow_mul, ← pow_mul]
        congr 1; zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith, show 1 ≤ q ^ 2 by nlinarith]; ring
      -- Compute `Fp.eval (lam * u) = lam^(q^2) * (u + u^q + u^(q^2))`.
      have hU_eq : (U : Set K) =
          {v : K | ∃ u : K, u + u ^ q + u ^ (q ^ 2) = 0 ∧ v = lam * u} := by
        ext v
        have hv_mem : v ∈ U ↔ Fp.eval v = 0 := by
          simp only [Fp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C, Finset.prod_eq_zero_iff, Set.mem_toFinset, SetLike.mem_coe]
          constructor
          · intro hv; exact ⟨v, hv, add_self_K F v⟩
          · rintro ⟨u, hu, h0⟩; rwa [(add_eq_zero_iff_eq_K F v u).mp h0]
        rw [SetLike.mem_coe, hv_mem]
        have hFp_eval : ∀ u : K, Fp.eval (lam * u) = lam ^ (q ^ 2) * (u + u ^ q + u ^ (q ^ 2)) := by
          intro u
          rw [hF_eq]
          have hsum3 : (∑ i : Fin (r + 1), Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1)) =
              Polynomial.C (a 0) * Polynomial.X +
              Polynomial.C (a ⟨1, by omega⟩) * Polynomial.X ^ q +
              Polynomial.X ^ (q ^ 2) := by
            have hfin : (Finset.univ : Finset (Fin (r + 1))) =
                {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
              ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
                Fin.ext_iff, true_iff]; have := i.2; omega
            rw [hfin, Finset.sum_insert (by simp [Fin.ext_iff]),
              Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
            have har2 : a ⟨2, by omega⟩ = 1 := by
              convert har using 2; exact Fin.ext hr_eq2.symm
            simp only [pow_zero, pow_one, har2, map_one, one_mul, add_assoc]; rfl
          rw [hsum3]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, ha0_lam, ha1_lam, mul_pow]
          have h1 : lam ^ (q ^ 2 - 1) * (lam * u) = lam ^ (q ^ 2) * u := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by nlinarith : 1 ≤ q ^ 2)]
          have h2 : lam ^ (q ^ 2 - q) * (lam ^ q * u ^ q) = lam ^ (q ^ 2) * u ^ q := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by nlinarith : q ≤ q ^ 2)]
          rw [h1, h2]; ring
        constructor
        · intro hFv
          refine ⟨lam⁻¹ * v, ?_, (mul_inv_cancel_left₀ hlam0 v).symm⟩
          have h := hFp_eval (lam⁻¹ * v)
          rw [mul_inv_cancel_left₀ hlam0, hFv] at h
          exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hlam0)
        · rintro ⟨u, huT, rfl⟩
          rw [hFp_eval u, huT, mul_zero]
      -- Deduce `3 ∣ n` from `finrank (kerT F K) = 2`!
      have h3n : 3 ∣ n := by
        have hkerT_eq : (kerT F K).map (LinearMap.mulLeft F lam) = U := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_eq]
          simp only [LinearMap.mulLeft_apply, mem_kerT, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hdim_kerT : Module.finrank F (kerT F K) = 2 := by
          have e_mul := Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
            (mul_right_injective₀ hlam0) (kerT F K)
          rw [e_mul.finrank_eq, hkerT_eq]; exact hr_eq2
        have hnot_le : ¬ kerT F K ≤ subF F K 1 := by
          intro hle
          have hle1 : Module.finrank F (kerT F K) ≤ Module.finrank F (subF F K 1) :=
            Submodule.finrank_mono hle
          rw [hdim_kerT, finrank_subF_of_dvd (by decide) (one_dvd n)] at hle1
          omega
        obtain ⟨u, hu_kerT, hu_not1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        have hu_gcd : u ∈ subF F K (Nat.gcd 3 n) := by
          rw [← subF_inf_eq_gcd]
          exact ⟨kerT_le_subF3 hu_kerT, by rw [subF_finrank_eq_top]; trivial⟩
        by_contra hnot3
        have hgcd1 : Nat.gcd 3 n = 1 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3
        rw [hgcd1] at hu_gcd
        exact hu_not1 hu_gcd
      exact ⟨h3n, lam, hlam0, hU_eq⟩
    · -- Case `r ≥ 3`: `Odd r`, `r ∣ n`, and `U = lam * subF F K r`.
      right; right
      have hr3 : 3 ≤ r := by omega
      -- Compare terms of `LHS = RHS` whose exponent is divisible by `q`!
      -- Step 1: In `L₀`, term `i = 0` has exp `0`, every even `i ≥ 2` has exp `≡ 1 (mod q)`.
      -- In `L₁`, every odd `i` has exp `≡ 0 (mod q)`.
      -- Therefore `((L₀^(q+1) + X * L₁^(q+1)).coeff d)` for `q ∣ d` equals `(C (a 0) * L₀^q).coeff d`.
      have hL₀_split : L₀ = Polynomial.C (a 0) +
          ∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1)).erase 0,
            Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1)) := by
        change (∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1),
          Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))) = _
        have h0mem : (0 : Fin (r + 1)) ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1) := by
          simp [Even.zero]
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp only [Fin.val_zero, pow_zero, Nat.sub_self, Nat.zero_div, pow_zero, mul_one]
      have hL₀_mod : ∀ d : ℕ, (L₀ - Polynomial.C (a 0)).coeff d ≠ 0 → d % q = 1 := by
        intro d hd
        rw [hL₀_split, add_sub_cancel_left, Polynomial.finsetSum_coeff] at hd
        obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [Polynomial.coeff_C_mul_X_pow] at hci
        have hd_eq : (q ^ i.1 - 1) / (q ^ 2 - 1) = d := by
          by_contra hne; exact hci (ite_eq_right (Ne.symm hne))
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hi_ev : Even i.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hi2 : 2 ≤ i.1 := by
          rcases hi_ev with ⟨m, hm⟩
          have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        have hmul := hmul_even i.1 hi_ev
        rw [hd_eq] at hmul
        -- `d * (q^2 - 1) + 1 = q^i` ⇒ `d * q^2 + 1 = q^i + d`, and `q ∣ q^2`, `q ∣ q^i` ⇒ `d % q = 1`.
        have hd_eq2 : d * q ^ 2 + 1 = q ^ i.1 + d := by
          have h1 : d * (q ^ 2 - 1) + d = d * q ^ 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d (by nlinarith))]
          omega
        have hq_dvd1 : q ∣ d * q ^ 2 := dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_left q q) d
        have hq_dvd2 : q ∣ q ^ i.1 := dvd_pow_self q (by omega)
        have hmod := congrArg (· % q) hd_eq2
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd1, zero_add,
          Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd2, zero_add,
          Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hq1] at hmod
        exact hmod.symm
      have hL₁_mod : ∀ d : ℕ, L₁.coeff d ≠ 0 → d % q = 0 := by
        intro d hd
        rw [show L₁ = _ from rfl, Polynomial.finsetSum_coeff] at hd
        obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [Polynomial.coeff_C_mul_X_pow] at hci
        have hd_eq : (q ^ i.1 - q) / (q ^ 2 - 1) = d := by
          by_contra hne; exact hci (ite_eq_right (Ne.symm hne))
        have hi_odd : Odd i.1 := (Finset.mem_filter.mp hi).2
        have hmul := hmul_odd i.1 hi_odd
        rw [hd_eq] at hmul
        have hd_eq2 : d * q ^ 2 + q = q ^ i.1 + d := by
          have h1 : d * (q ^ 2 - 1) + d = d * q ^ 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d (by nlinarith))]
          omega
        have hq_dvd1 : q ∣ d * q ^ 2 := dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_left q q) d
        have hq_dvd2 : q ∣ q ^ i.1 := dvd_pow_self q (by rcases hi_odd with ⟨m, hm⟩; omega)
        have hmod := congrArg (· % q) hd_eq2
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd1, Nat.mod_self, add_zero, Nat.zero_mod,
          Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd2, zero_add, Nat.mod_mod] at hmod
        exact hmod.symm
      have hpow_q_mod : ∀ P : Polynomial K, ∀ d : ℕ, (P ^ q).coeff d ≠ 0 → d % q = 0 := by
        intro P d hd
        have hPq : P ^ q = ∑ j ∈ P.support, Polynomial.C (P.coeff j ^ q) * Polynomial.X ^ (j * q) := by
          conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
          have h1 := pow_q_sum_poly (F := F) P.support (fun j => Polynomial.C (P.coeff j) * Polynomial.X ^ j) 1
          simp only [pow_one] at h1
          rw [h1]
          apply Finset.sum_congr rfl; intro j _; rw [mul_pow, ← map_pow, ← pow_mul]
        rw [hPq, Polynomial.finsetSum_coeff] at hd
        obtain ⟨j, _, hcj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [Polynomial.coeff_C_mul_X_pow] at hcj
        have hd_eq : j * q = d := by by_contra hne; exact hcj (ite_eq_right (Ne.symm hne))
        rw [← hd_eq]; exact Nat.mul_mod_left j q
      -- Show `C (a 0) * L₀^q = C (b' 0)⁻¹ * ∑_{i=1}^r C (b' i) * X^((q^r - q^i)/(q-1))`!
      set RHS_q : Polynomial K :=
        Polynomial.C (b' 0)⁻¹ *
          ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase 0,
            Polynomial.C (b' i) * Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))
      have hq_part_eq : Polynomial.C (a 0) * L₀ ^ q = RHS_q := by
        ext d
        by_cases hd0 : d % q = 0
        · -- For `q ∣ d`, compare `LHS.coeff d` and `RHS.coeff d`!
          have hL_d : LHS.coeff d = (Polynomial.C (a 0) * L₀ ^ q).coeff d := by
            have hdecomp : LHS = Polynomial.C (a 0) * L₀ ^ q +
                (L₀ - Polynomial.C (a 0)) * L₀ ^ q + Polynomial.X * (L₁ * L₁ ^ q) := by
              show L₀ ^ (q + 1) + Polynomial.X * L₁ ^ (q + 1) = _
              rw [pow_succ', pow_succ']; ring
            rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add]
            have hzero1 : ((L₀ - Polynomial.C (a 0)) * L₀ ^ q).coeff d = 0 := by
              rw [Polynomial.coeff_mul]
              apply Finset.sum_eq_zero
              intro p hp
              by_cases h1 : (L₀ - Polynomial.C (a 0)).coeff p.1 = 0
              · rw [h1, zero_mul]
              · by_cases h2 : (L₀ ^ q).coeff p.2 = 0
                · rw [h2, mul_zero]
                · exfalso
                  have hm1 := hL₀_mod p.1 h1
                  have hm2 := hpow_q_mod L₀ p.2 h2
                  have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
                  have : d % q = 1 := by
                    rw [← hsum, Nat.add_mod, hm1, hm2, add_zero, Nat.mod_eq_of_lt hq1]
                  omega
            have hzero2 : (Polynomial.X * (L₁ * L₁ ^ q)).coeff d = 0 := by
              rcases d with _ | d'
              · simp
              · rw [Polynomial.coeff_X_mul, Polynomial.coeff_mul]
                apply Finset.sum_eq_zero
                intro p hp
                by_cases h1 : L₁.coeff p.1 = 0
                · rw [h1, zero_mul]
                · by_cases h2 : (L₁ ^ q).coeff p.2 = 0
                  · rw [h2, mul_zero]
                  · exfalso
                    have hm1 := hL₁_mod p.1 h1
                    have hm2 := hpow_q_mod L₁ p.2 h2
                    have hsum : p.1 + p.2 = d' := Finset.mem_antidiagonal.mp hp
                    have : (d' + 1) % q = 1 := by
                      rw [Nat.add_mod d' 1, ← hsum, Nat.add_mod p.1 p.2, hm1, hm2, add_zero, Nat.zero_mod,
                        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq1]
                    omega
            rw [hzero1, hzero2, add_zero, add_zero]
          have hR_d : RHS.coeff d = RHS_q.coeff d := by
            have hsplit : RHS = Polynomial.X ^ ((q ^ r - 1) / (q - 1)) + RHS_q := by
              dsimp only [RHS, RHS_q]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1))), mul_add]
              simp only [Fin.val_zero, pow_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb'0,
                map_one, one_mul]
            rw [hsplit, Polynomial.coeff_add]
            have hne : (q ^ r - 1) / (q - 1) ≠ d := by
              intro heq
              have hmul := hmul_sub1 0 (Nat.zero_le r)
              simp only [pow_zero] at hmul
              rw [heq] at hmul
              have h1le : 1 ≤ q ^ r := Nat.one_le_pow r q hqpos
              have h1 : d * q + 1 = q ^ r + d := by
                have : d * (q - 1) + d = d * q := by
                  rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hqpos)]
                omega
              have hq_dvd : q ∣ q ^ r := dvd_pow_self q (by omega)
              have hmod := congrArg (· % q) h1
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hq1,
                Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd, zero_add, Nat.mod_mod, hd0] at hmod
              omega
            rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm, zero_add]
          rw [← hL_d, hLHS_eq_RHS, hR_d]
        · -- For `¬ q ∣ d`, BOTH sides have coeff `0`!
          have hL0 : (Polynomial.C (a 0) * L₀ ^ q).coeff d = 0 := by
            rw [Polynomial.coeff_C_mul]
            have h0 : (L₀ ^ q).coeff d = 0 := by
              by_contra hne; exact hd0 (hpow_q_mod L₀ d hne)
            rw [h0, mul_zero]
          have hR0 : RHS_q.coeff d = 0 := by
            simp only [RHS_q, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
            have hsum0 : (∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).erase 0,
                b' i * (Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))).coeff d) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              rw [Polynomial.coeff_X_pow]
              have hne : (q ^ r - q ^ i.1) / (q - 1) ≠ d := by
                intro heq
                have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
                have hmul := hmul_sub1 i.1 (Nat.lt_succ_iff.mp i.2)
                rw [heq] at hmul
                have hle_qi : q ^ i.1 ≤ q ^ r := Nat.pow_le_pow_right hqpos (Nat.lt_succ_iff.mp i.2)
                have h1 : d * q + q ^ i.1 = q ^ r + d := by
                  have : d * (q - 1) + d = d * q := by
                    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right d hqpos)]
                  omega
                have hq_dvd1 : q ∣ q ^ i.1 := dvd_pow_self q (by omega)
                have hq_dvd2 : q ∣ q ^ r := dvd_pow_self q (by omega)
                have hmod := congrArg (· % q) h1
                rw [Nat.add_mod, Nat.mul_mod_left, Nat.dvd_iff_mod_eq_zero.mp hq_dvd1,
                  add_zero, Nat.zero_mod, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hq_dvd2,
                  zero_add, Nat.mod_mod] at hmod
                exact hd0 hmod.symm
              rw [ite_eq_right hne.symm, mul_zero]
            rw [hsum0, mul_zero]
          rw [hL0, hR0]
      -- Step 2: Expand `C (a 0) * L₀^q` explicitly and prove disjointness of positive exponents on LHS vs RHS!
      have hL₀q_expand : Polynomial.C (a 0) * L₀ ^ q =
          ∑ i ∈ (Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1),
            Polynomial.C (a 0 * a i ^ q) * Polynomial.X ^ (q * ((q ^ i.1 - 1) / (q ^ 2 - 1))) := by
        have h1 := pow_q_sum_poly (F := F)
          ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1))
          (fun i => Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))) 1
        simp only [pow_one] at h1
        rw [show L₀ ^ q = _ from h1, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← pow_mul, mul_comm q]
      -- Disjointness of positive exponents (5-line proof!):
      have hexp_disj : ∀ i : Fin (r + 1), Even i.1 → 0 < i.1 →
          ∀ j : Fin (r + 1), 0 < j.1 → j.1 < r →
            q * ((q ^ i.1 - 1) / (q ^ 2 - 1)) ≠ (q ^ r - q ^ j.1) / (q - 1) := by
        intro i hi_ev hi_pos j hj_pos hj_lt heq
        have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          have : q ^ 2 = (q - 1) * (q + 1) + 1 := by zify [show 1 ≤ q by omega]; ring
          omega
        have hi2 : 2 ≤ i.1 := by rcases hi_ev with ⟨m, hm⟩; omega
        have h1 := hmul_even i.1 hi_ev
        have h2 := hmul_sub1 j.1 (Nat.lt_succ_iff.mp j.2)
        have hmul_eq : q * (q ^ i.1 - 1) = (q + 1) * (q ^ r - q ^ j.1) := by
          have hA : q * ((q ^ i.1 - 1) / (q ^ 2 - 1)) * (q ^ 2 - 1) = q * (q ^ i.1 - 1) := by
            rw [mul_assoc, Nat.div_mul_cancel (by rcases hi_ev with ⟨m, hm⟩; rw [show i.1 = 2 * m by omega]; exact hdiv_even m)]
          have hB : ((q ^ r - q ^ j.1) / (q - 1)) * (q ^ 2 - 1) = (q + 1) * (q ^ r - q ^ j.1) := by
            rw [hq2_sub, ← mul_assoc, h2, mul_comm]
          rw [← hA, heq, hB]
        -- Divide by `q`: `q^i - 1 = (q + 1) * (q^(r-1) - q^(j-1))`.
        have hdiv_q : q ^ i.1 - 1 = (q + 1) * (q ^ (r - 1) - q ^ (j.1 - 1)) := by
          apply Nat.eq_of_mul_eq_mul_left hqpos
          have hqr : q * (q ^ (r - 1) - q ^ (j.1 - 1)) = q ^ r - q ^ j.1 := by
            rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ',
              Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel (by omega : 1 ≤ j.1)]
          rw [hmul_eq, ← mul_assoc, mul_comm q (q + 1), mul_assoc, hqr]
        -- Must have `j = 1` (else `q ∣ RHS` while `q ∤ q^i - 1`).
        have hj1 : j.1 = 1 := by
          by_contra hne
          have hj2 : 2 ≤ j.1 := by omega
          have hq_r : q ∣ q ^ (r - 1) := dvd_pow_self q (by omega)
          have hq_j : q ∣ q ^ (j.1 - 1) := dvd_pow_self q (by omega)
          have hq_rhs : q ∣ q ^ i.1 - 1 := by
            rw [hdiv_q]; exact dvd_mul_of_dvd_right (Nat.dvd_sub hq_r hq_j) _
          have hq_lhs : q ∣ q ^ i.1 := dvd_pow_self q (by omega)
          have hq_one : q ∣ 1 := by
            have := Nat.dvd_sub hq_lhs hq_rhs
            rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ hqpos)] at this
          have := Nat.le_of_dvd one_pos hq_one
          omega
        -- Substitute `j = 1`: `q^i + q = q^r + q^(r-1)`, contradicting `q^2 ∣ q^i, q^r, q^(r-1)`!
        rw [hj1, Nat.sub_self, pow_zero] at hdiv_q
        have hsum_eq : q ^ i.1 + q = q ^ r + q ^ (r - 1) := by
          have hle1 : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ hqpos
          have hle2 : 1 ≤ q ^ i.1 := Nat.one_le_pow _ _ hqpos
          have hR : (q + 1) * (q ^ (r - 1) - 1) + (q + 1) = q ^ r + q ^ (r - 1) := by
            rw [← mul_add_one, Nat.sub_add_cancel hle1, add_mul, one_mul, ← pow_succ',
              Nat.sub_add_cancel (by omega : 1 ≤ r)]
          omega
        have hq2_i : q ^ 2 ∣ q ^ i.1 := pow_dvd_pow q hi2
        have hq2_r : q ^ 2 ∣ q ^ r := pow_dvd_pow q (by omega)
        have hq2_r1 : q ^ 2 ∣ q ^ (r - 1) := pow_dvd_pow q (by omega)
        have hq2_q : q ^ 2 ∣ q := by
          have h := Nat.dvd_sub (dvd_add hq2_r hq2_r1) hq2_i
          rwa [← hsum_eq, Nat.add_sub_cancel_left] at h
        have := Nat.le_of_dvd hqpos hq2_q
        nlinarith
      -- Injectivity of exponents on LHS and on RHS:
      have hL_exp_inj : ∀ i₁ i₂ : Fin (r + 1), Even i₁.1 → Even i₂.1 →
          q * ((q ^ i₁.1 - 1) / (q ^ 2 - 1)) = q * ((q ^ i₂.1 - 1) / (q ^ 2 - 1)) → i₁ = i₂ := by
        intro i₁ i₂ h₁ h₂ heq
        have hdiv := Nat.eq_of_mul_eq_mul_left hqpos heq
        have hm1 := hmul_even i₁.1 h₁
        have hm2 := hmul_even i₂.1 h₂
        have hpow : q ^ i₁.1 = q ^ i₂.1 := by rw [← hm1, ← hm2, hdiv]
        exact Fin.ext (Nat.pow_right_injective hq1 hpow)
      have hR_exp_inj : ∀ j₁ j₂ : Fin (r + 1),
          (q ^ r - q ^ j₁.1) / (q - 1) = (q ^ r - q ^ j₂.1) / (q - 1) → j₁ = j₂ := by
        intro j₁ j₂ heq
        have hm1 := hmul_sub1 j₁.1 (Nat.lt_succ_iff.mp j₁.2)
        have hm2 := hmul_sub1 j₂.1 (Nat.lt_succ_iff.mp j₂.2)
        have hsub : q ^ r - q ^ j₁.1 = q ^ r - q ^ j₂.1 := by rw [← hm1, ← hm2, heq]
        have hle1 : q ^ j₁.1 ≤ q ^ r := Nat.pow_le_pow_right hqpos (Nat.lt_succ_iff.mp j₁.2)
        have hle2 : q ^ j₂.1 ≤ q ^ r := Nat.pow_le_pow_right hqpos (Nat.lt_succ_iff.mp j₂.2)
        have hpow : q ^ j₁.1 = q ^ j₂.1 := by omega
        exact Fin.ext (Nat.pow_right_injective hq1 hpow)
      -- Compare coefficients in `hq_part_eq`!
      have ha_even_zero : ∀ i : Fin (r + 1), Even i.1 → 0 < i.1 → a i = 0 := by
        intro i hi_ev hi_pos
        set d := q * ((q ^ i.1 - 1) / (q ^ 2 - 1))
        have hL_d : (Polynomial.C (a 0) * L₀ ^ q).coeff d = a 0 * a i ^ q := by
          rw [hL₀q_expand, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single i]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro i' hi' hne
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
            intro h; exact hne (hL_exp_inj i' i (Finset.mem_filter.mp hi').2 hi_ev h.symm)
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ev⟩)).elim
        have hR_d : RHS_q.coeff d = 0 := by
          simp only [RHS_q, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          have hsum0 : (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).erase 0,
              b' j * (Polynomial.X ^ ((q ^ r - q ^ j.1) / (q - 1))).coeff d) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
            intro h
            have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0))
            by_cases hjr : j.1 < r
            · exact hexp_disj i hi_ev hi_pos j hj_pos hjr h
            · have hj_eq : j.1 = r := by have := j.2; omega
              rw [hj_eq, Nat.sub_self, Nat.zero_div] at h
              have hd_pos : 0 < d := by
                have hi2 : 2 ≤ i.1 := by rcases hi_ev with ⟨m, hm⟩; omega
                have hle : q ^ 2 ≤ q ^ i.1 := Nat.pow_le_pow_right hqpos hi2
                have hq2p : 0 < q ^ 2 - 1 := by
                  have h4 : 4 ≤ q ^ 2 := by nlinarith
                  omega
                exact Nat.mul_pos hqpos (Nat.div_pos (by omega) hq2p)
              omega
          rw [hsum0, mul_zero]
        have h0 : a 0 * a i ^ q = 0 := by rw [← hL_d, hq_part_eq, hR_d]
        have haq0 := (mul_eq_zero.mp h0).resolve_left ha0
        exact eq_zero_of_pow_eq_zero haq0
      have hb_mid_zero : ∀ j : Fin (r + 1), 0 < j.1 → j.1 < r → b' j = 0 := by
        intro j hj_pos hj_lt
        set d := (q ^ r - q ^ j.1) / (q - 1)
        have hR_d : RHS_q.coeff d = (b' 0)⁻¹ * b' j := by
          simp only [RHS_q, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single j]
          · simp [d]
          · intro j' _ hne
            rw [Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
            intro h; exact hne (hR_exp_inj j' j h.symm)
          · intro h; exact (h (Finset.mem_erase.mpr ⟨fun h0 => by have hv := congrArg Fin.val h0; simp only [Fin.val_zero] at hv; omega, Finset.mem_univ _⟩)).elim
        have hL_d : (Polynomial.C (a 0) * L₀ ^ q).coeff d = 0 := by
          rw [hL₀q_expand, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          intro h
          have hi_ev := (Finset.mem_filter.mp hi).2
          by_cases hi0 : i.1 = 0
          · rw [hi0, pow_zero, Nat.sub_self, Nat.zero_div, mul_zero] at h
            have hd_pos : 0 < d := by
              have hlt : q ^ j.1 < q ^ r := Nat.pow_lt_pow_right hq1 hj_lt
              have hdiv := hdiv_sub1 j.1 (Nat.lt_succ_iff.mp j.2)
              exact Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
            omega
          · exact hexp_disj i hi_ev (Nat.pos_of_ne_zero hi0) j hj_pos hj_lt h.symm
        have h0 : (b' 0)⁻¹ * b' j = 0 := by rw [← hR_d, ← hq_part_eq, hL_d]
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hb'0)
      -- Deduce `Odd r` (since `a r = 1 ≠ 0`), `L₀ = C (a 0)`, and `a 0^(q+1) = (b' 0)⁻¹`.
      have hr_odd : Odd r := by
        rcases Nat.even_or_odd r with hev | hodd
        · exfalso
          exact one_ne_zero (har.symm.trans (ha_even_zero ⟨r, Nat.lt_succ_self r⟩ hev (show 0 < r by omega)))
        · exact hodd
      have hL₀_const : L₀ = Polynomial.C (a 0) := by
        rw [hL₀_split]
        have hsum0 : (∑ i ∈ ((Finset.univ : Finset (Fin (r + 1))).filter (fun i => Even i.1)).erase 0,
            Polynomial.C (a i) * Polynomial.X ^ ((q ^ i.1 - 1) / (q ^ 2 - 1))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi_ne0 : 0 < i.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
          have hi_ev : Even i.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          rw [ha_even_zero i hi_ev hi_ne0, map_zero, zero_mul]
        rw [hsum0, add_zero]
      have hRHS_simpl : RHS = Polynomial.X ^ ((q ^ r - 1) / (q - 1)) + Polynomial.C (b' 0)⁻¹ := by
        show Polynomial.C (b' 0)⁻¹ * _ = _
        have hsum : (∑ i : Fin (r + 1), Polynomial.C (b' i) * Polynomial.X ^ ((q ^ r - q ^ i.1) / (q - 1))) =
            Polynomial.C (b' 0) * Polynomial.X ^ ((q ^ r - 1) / (q - 1)) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1))),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega, Finset.mem_univ ⟨r, Nat.lt_succ_self r⟩⟩)]
          have hmid0 : (∑ x ∈ ((Finset.univ : Finset (Fin (r + 1))).erase 0).erase ⟨r, Nat.lt_succ_self r⟩,
              Polynomial.C (b' x) * Polynomial.X ^ ((q ^ r - q ^ x.1) / (q - 1))) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hj_r : j.1 < r := by
              have hne := (Finset.mem_erase.mp hj).1
              have hjlt := j.2; by_contra hge; exact hne (Fin.ext (show j.1 = r by omega))
            have hj_0 : 0 < j.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h))
            rw [hb_mid_zero j hj_0 hj_r, map_zero, zero_mul]
          rw [hmid0, add_zero]
          simp only [Fin.val_zero, pow_zero, Nat.sub_self, Nat.zero_div, hb'r, map_one, mul_one]
        rw [hsum, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb'0, map_one, one_mul, mul_one]
      have ha0_pow_eq : a 0 ^ (q + 1) = (b' 0)⁻¹ := by
        have h := congrArg (fun P => P.coeff 0) hLHS_eq_RHS
        rw [hRHS_simpl] at h
        change (L₀ ^ (q + 1) + Polynomial.X * L₁ ^ (q + 1)).coeff 0 = _ at h
        rw [hL₀_const, ← map_pow, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_left rfl,
          Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          ite_eq_right (by
            have h1 := hmul_sub1 0 (Nat.zero_le r); simp only [pow_zero] at h1
            have hlt : 1 < q ^ r := lt_of_lt_of_le hq1 (by simpa using Nat.pow_le_pow_right hqpos (show 1 ≤ r by omega))
            intro h0; rw [← h0, zero_mul] at h1; omega),
          zero_add, Polynomial.coeff_C, ite_eq_left rfl] at h
        exact h
      -- Now `X * L₁^(q+1) = X^((q^r - 1)/(q-1))`, so `L₁^(q+1) = X^((q^r - q)/(q-1))`.
      have hXL₁ : Polynomial.X * L₁ ^ (q + 1) = Polynomial.X ^ ((q ^ r - 1) / (q - 1)) := by
        have h := hLHS_eq_RHS
        change L₀ ^ (q + 1) + Polynomial.X * L₁ ^ (q + 1) = RHS at h
        rw [hL₀_const, ← map_pow, ha0_pow_eq, hRHS_simpl] at h
        have h0 : Polynomial.X * L₁ ^ (q + 1) + Polynomial.X ^ ((q ^ r - 1) / (q - 1)) = 0 := by
          have hc : Polynomial.C (b' 0)⁻¹ + Polynomial.C (b' 0)⁻¹ = (0 : Polynomial K) :=
            add_self_poly (F := F) _
          have h1 : (Polynomial.C (b' 0)⁻¹ + Polynomial.X * L₁ ^ (q + 1)) +
              (Polynomial.X ^ ((q ^ r - 1) / (q - 1)) + Polynomial.C (b' 0)⁻¹) = 0 := by
            rw [h, add_self_poly (F := F)]
          calc Polynomial.X * L₁ ^ (q + 1) + Polynomial.X ^ ((q ^ r - 1) / (q - 1))
              = (Polynomial.X * L₁ ^ (q + 1) + Polynomial.X ^ ((q ^ r - 1) / (q - 1))) +
                (Polynomial.C (b' 0)⁻¹ + Polynomial.C (b' 0)⁻¹) := by rw [hc, add_zero]
            _ = (Polynomial.C (b' 0)⁻¹ + Polynomial.X * L₁ ^ (q + 1)) +
                (Polynomial.X ^ ((q ^ r - 1) / (q - 1)) + Polynomial.C (b' 0)⁻¹) := by ring
            _ = 0 := h1
        have hneg : Polynomial.X * L₁ ^ (q + 1) = -(Polynomial.X ^ ((q ^ r - 1) / (q - 1))) :=
          eq_neg_of_add_eq_zero_left h0
        have hneg_self : -(Polynomial.X ^ ((q ^ r - 1) / (q - 1)) : Polynomial K) =
            Polynomial.X ^ ((q ^ r - 1) / (q - 1)) :=
          neg_eq_iff_add_eq_zero.mpr (add_self_poly (F := F) _)
        rw [hneg, hneg_self]
      set d₁ := (q ^ r - q) / (q ^ 2 - 1)
      have hpow_rel : (q ^ r - 1) / (q - 1) = (q + 1) * d₁ + 1 := by
        have h1 : d₁ * (q ^ 2 - 1) = q ^ r - q := by
          have := hmul_odd r hr_odd; dsimp only [d₁]; omega
        have h2 := hmul_sub1 0 (Nat.zero_le r)
        simp only [pow_zero] at h2
        have hq2_sub : q ^ 2 - 1 = (q - 1) * (q + 1) := by
          have : q ^ 2 = (q - 1) * (q + 1) + 1 := by zify [show 1 ≤ q by omega]; ring
          omega
        have hq_le : q ≤ q ^ r := by simpa using Nat.pow_le_pow_right hqpos (show 1 ≤ r by omega)
        have hqsub_pos : 0 < q - 1 := by omega
        apply Nat.eq_of_mul_eq_mul_right hqsub_pos
        rw [h2, add_mul, one_mul]
        have h1' : (q + 1) * d₁ * (q - 1) = q ^ r - q := by
          calc (q + 1) * d₁ * (q - 1)
              = d₁ * ((q - 1) * (q + 1)) := by ring
            _ = d₁ * (q ^ 2 - 1) := by rw [← hq2_sub]
            _ = q ^ r - q := h1
        rw [h1']; omega
      have hL₁_pow : L₁ ^ (q + 1) = Polynomial.X ^ ((q + 1) * d₁) := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
        rw [hXL₁, hpow_rel, pow_succ']
      -- Use `natTrailingDegree` to deduce `L₁ = X^d₁`!
      have hL₁_ne0 : L₁ ≠ 0 := by
        intro h0; rw [h0, zero_pow (by omega)] at hL₁_pow
        exact pow_ne_zero _ (Polynomial.X_ne_zero (R := K)) hL₁_pow.symm
      have hL₁_monic : L₁.Monic := by
        have h1 : (L₁ ^ (q + 1)).Monic := by rw [hL₁_pow]; exact Polynomial.monic_X_pow _
        -- `L₁` has leading coeff `a r = 1` (already proved `L₁` is monic of degree `d₁` for odd `r`, or directly from `hL₁_pow`!).
        have hlc_pow : L₁.leadingCoeff ^ (q + 1) = 1 := by
          rw [← Polynomial.leadingCoeff_pow, h1.leadingCoeff]
        -- Even cleaner: `L₁.natDegree = d₁` from `hL₁_pow`, and `L₁.coeff d₁ = a r = 1`!
        have hdeg : L₁.natDegree = d₁ := by
          have h := congrArg Polynomial.natDegree hL₁_pow
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) h
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
        rw [show L₁ = _ from rfl, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
        · simp only [d₁, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]; exact har
        · intro i hi hne
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          intro h
          have hi_odd := (Finset.mem_filter.mp hi).2
          have ho1 := hmul_odd i.1 hi_odd
          have ho2 := hmul_odd r hr_odd
          dsimp only [d₁] at h
          have hpow : q ^ i.1 = q ^ r := by rw [← ho1, ← ho2, h.symm]
          exact hne (Fin.ext (Nat.pow_right_injective hq1 hpow))
        · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_odd⟩)).elim
      have htrail_pow : ∀ k : ℕ, (L₁ ^ k).natTrailingDegree = k * L₁.natTrailingDegree := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Polynomial.natTrailingDegree_mul (pow_ne_zero k hL₁_ne0) hL₁_ne0, ih,
            Nat.succ_mul]
      have hL₁_eq : L₁ = Polynomial.X ^ d₁ := by
        have hdeg : L₁.natDegree = d₁ := by
          have h := congrArg Polynomial.natDegree hL₁_pow
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) h
        have htrail : L₁.natTrailingDegree = d₁ := by
          have h := congrArg Polynomial.natTrailingDegree hL₁_pow
          rw [htrail_pow, Polynomial.natTrailingDegree_X_pow] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1) h
        rw [← hdeg]
        exact hL₁_monic.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr (htrail.trans hdeg.symm)
      -- Hence `Fp = C (a 0) * X + X^(q^r)`!
      have hFp_eq : Fp = Polynomial.C (a 0) * Polynomial.X + Polynomial.X ^ (q ^ r) := by
        have ha_odd_zero : ∀ i : Fin (r + 1), Odd i.1 → i.1 < r → a i = 0 := by
          intro i hi_odd hi_lt
          have hcoeff := congrArg (fun P => P.coeff ((q ^ i.1 - q) / (q ^ 2 - 1))) hL₁_eq
          rw [show L₁ = _ from rfl, Polynomial.finsetSum_coeff] at hcoeff
          rw [Finset.sum_eq_single i] at hcoeff
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoeff
            rw [hcoeff, Polynomial.coeff_X_pow, ite_eq_right]
            intro h
            have ho1 := hmul_odd i.1 hi_odd
            have ho2 := hmul_odd r hr_odd
            dsimp only [d₁] at h
            have hpow : q ^ i.1 = q ^ r := by rw [← ho1, ← ho2, h]
            have := Nat.pow_right_injective hq1 hpow
            omega
          · intro j hj hne
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
            intro h
            have hj_odd := (Finset.mem_filter.mp hj).2
            have ho1 := hmul_odd j.1 hj_odd
            have ho2 := hmul_odd i.1 hi_odd
            have hpow : q ^ j.1 = q ^ i.1 := by rw [← ho1, ← ho2, h.symm]
            exact hne (Fin.ext (Nat.pow_right_injective hq1 hpow))
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_odd⟩)).elim
        rw [hF_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega, Finset.mem_univ ⟨r, Nat.lt_succ_self r⟩⟩)]
        have hmid0 : (∑ x ∈ ((Finset.univ : Finset (Fin (r + 1))).erase 0).erase ⟨r, Nat.lt_succ_self r⟩,
            Polynomial.C (a x) * Polynomial.X ^ (q ^ x.1)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi_r : i.1 < r := by
            have hne := (Finset.mem_erase.mp hi).1
            have hilt := i.2; by_contra hge; exact hne (Fin.ext (show i.1 = r by omega))
          have hi_0 : 0 < i.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h))
          rcases Nat.even_or_odd i.1 with hev | hodd
          · rw [ha_even_zero i hev hi_0, map_zero, zero_mul]
          · rw [ha_odd_zero i hodd hi_r, map_zero, zero_mul]
        rw [hmid0, add_zero]
        have har' : a ⟨r, Nat.lt_succ_self r⟩ = 1 := har
        simp only [Fin.val_zero, pow_zero, pow_one, har', map_one, one_mul]; rfl
      -- Pick `lam ∈ U, lam ≠ 0`: then `a 0 = lam^(q^r - 1)`, `U = lam * subF F K r`, and `r ∣ n`!
      have hU_ne : U ≠ ⊥ := by intro h; dsimp only [r] at hr0; rw [h, finrank_bot] at hr0; exact hr0 rfl
      obtain ⟨lam, hlamU, hlam0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      have hFp_lam : Fp.eval lam = 0 := by
        simp only [Fp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Set.mem_toFinset.mpr hlamU) (add_self_K F lam)
      rw [hFp_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X] at hFp_lam
      have ha0_lam : a 0 = lam ^ (q ^ r - 1) := by
        have h1 := (add_eq_zero_iff_eq_K F _ _).mp hFp_lam
        apply mul_right_cancel₀ hlam0
        rw [h1, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hqpos)]
      have hU_eq : (U : Set K) =
          {v : K | ∃ u : K, u ^ (q ^ r) = u ∧ v = lam * u} := by
        ext v
        have hv_mem : v ∈ U ↔ Fp.eval v = 0 := by
          simp only [Fp, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C, Finset.prod_eq_zero_iff, Set.mem_toFinset, SetLike.mem_coe]
          constructor
          · intro hv; exact ⟨v, hv, add_self_K F v⟩
          · rintro ⟨u, hu, h0⟩; rwa [(add_eq_zero_iff_eq_K F v u).mp h0]
        rw [SetLike.mem_coe, hv_mem]
        have heval : ∀ u : K, Fp.eval (lam * u) = lam ^ (q ^ r) * (u + u ^ (q ^ r)) := by
          intro u
          rw [hFp_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X, ha0_lam, mul_pow,
            ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hqpos), mul_add]
        constructor
        · intro hFv
          refine ⟨lam⁻¹ * v, ?_, (mul_inv_cancel_left₀ hlam0 v).symm⟩
          have h := heval (lam⁻¹ * v)
          rw [mul_inv_cancel_left₀ hlam0, hFv] at h
          have h0 := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hlam0)
          exact ((add_eq_zero_iff_eq_K F _ _).mp h0).symm
        · rintro ⟨u, hu, rfl⟩
          rw [heval u, hu, add_self_K F, mul_zero]
      have hrn : r ∣ n := by
        have hsub_eq : (subF F K r).map (LinearMap.mulLeft F lam) = U := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_eq]
          simp only [LinearMap.mulLeft_apply, mem_subF, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hdim_sub : Module.finrank F (subF F K r) = r := by
          have e_mul := Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
            (mul_right_injective₀ hlam0) (subF F K r)
          rw [e_mul.finrank_eq, hsub_eq]
        have hcard_sub : Nat.card (subF F K r) = Fintype.card F ^ r := by
          rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := subF F K r), hdim_sub]
        exact dvd_finrank_of_card_subF (show 0 < r by omega) hcard_sub
      exact ⟨hr_odd, hrn, lam, hlam0, hU_eq⟩
  · -- Direction (←): sufficiency!
    rintro (hr0 | ⟨h3n, lam, hlam0, hU_eq⟩ | ⟨hr_odd, hrn, lam, hlam0, hU_eq⟩)
    · -- `r = 0`: `U = ⊥`, `V = ⊥`.
      refine ⟨⊥, by rw [finrank_bot, hr0], ?_⟩
      have hU_bot : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
      ext z; simp [hU_bot]
    · -- `3 ∣ n` and `U = lam * ker T`: `V = lam^(-(q+1)) * ker T`!
      refine ⟨(kerT F K).map (LinearMap.mulLeft F (lam ^ (q + 1))⁻¹), ?_, ?_⟩
      · have hU_sub : U = (kerT F K).map (LinearMap.mulLeft F lam) := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_eq]
          simp only [LinearMap.mulLeft_apply, mem_kerT, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hlam_inv0 : (lam ^ (q + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hlam0)
        dsimp only [r]
        rw [hU_sub,
          (Submodule.equivMapOfInjective (LinearMap.mulLeft F (lam ^ (q + 1))⁻¹)
            (mul_right_injective₀ hlam_inv0) (kerT F K)).finrank_eq.symm,
          (Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
            (mul_right_injective₀ hlam0) (kerT F K)).finrank_eq.symm]
      · -- Show `π '' kerT = kerT`, then scale by `lam`!
        have hpi_kerT_mem : ∀ u ∈ kerT F K, (u ^ (q + 1))⁻¹ ∈ kerT F K := by
          intro u hu
          by_cases hu0 : u = 0
          · subst hu0; simp [zero_pow (by omega : q + 1 ≠ 0)]
          · rw [mem_kerT]
            have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
            have hu3 : u ^ (q ^ 3) = u := mem_subF.mp (kerT_le_subF3 hu)
            have hinv0 : (u ^ (q ^ 2 + q + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hu0)
            have h1 : (u ^ (q + 1))⁻¹ = (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ 2) := by
              apply mul_left_cancel₀ (pow_ne_zero (q ^ 2 + q + 1) hu0)
              apply mul_right_cancel₀ (pow_ne_zero (q + 1) hu0)
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one,
                ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul, ← pow_add, ← add_assoc]
            have h2 : ((u ^ (q + 1))⁻¹) ^ q = (u ^ (q ^ 2 + q + 1))⁻¹ * u := by
              rw [inv_pow, ← pow_mul]
              apply mul_left_cancel₀ (pow_ne_zero (q ^ 2 + q + 1) hu0)
              apply mul_right_cancel₀ (pow_ne_zero ((q + 1) * q) hu0)
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one,
                ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul, ← pow_succ']
              congr 1; ring
            have h3 : ((u ^ (q + 1))⁻¹) ^ (q ^ 2) = (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ q := by
              rw [inv_pow, ← pow_mul]
              have hexp : u ^ ((q + 1) * q ^ 2) = u ^ (q ^ 2 + 1) := by
                have : (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 := by ring
                rw [this, pow_add, hu3, mul_comm, ← pow_succ]
              rw [hexp]
              apply mul_left_cancel₀ (pow_ne_zero (q ^ 2 + q + 1) hu0)
              apply mul_right_cancel₀ (pow_ne_zero (q ^ 2 + 1) hu0)
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one,
                ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul, ← pow_add]
              congr 1; ring
            change (u ^ (q + 1))⁻¹ + ((u ^ (q + 1))⁻¹) ^ q + ((u ^ (q + 1))⁻¹) ^ (q ^ 2) = 0
            rw [h3, h2, h1]
            calc (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ 2) + (u ^ (q ^ 2 + q + 1))⁻¹ * u +
                  (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ q
                = (u ^ (q ^ 2 + q + 1))⁻¹ * (u + u ^ q + u ^ (q ^ 2)) := by ring
              _ = 0 := by rw [huT, mul_zero]
        have hpi_kerT_inj : Set.InjOn (fun u : K => (u ^ (q + 1))⁻¹) (kerT F K : Set K) := by
          have hbij3 := pow_e_bijOn_subF (F := F) (K := K) (k := 1) (r := 3)
            (by decide) (by decide) (by simp only [Nat.gcd_one_left, Nat.div_one]; exact ⟨1, rfl⟩)
          intro x hx y hy hxy
          have hpow : x ^ (q ^ 1 + 1) = y ^ (q ^ 1 + 1) := by
            simpa only [pow_one] using inv_injective hxy
          exact hbij3.injOn (kerT_le_subF3 hx) (kerT_le_subF3 hy) hpow
        have hpi_kerT_eq : (fun u : K => (u ^ (q + 1))⁻¹) '' (kerT F K : Set K) = (kerT F K : Set K) := by
          have hsub : ((kerT F K : Set K).toFinset.image (fun u : K => (u ^ (q + 1))⁻¹)) ⊆
              (kerT F K : Set K).toFinset := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
            exact Set.mem_toFinset.mpr (hpi_kerT_mem u (Set.mem_toFinset.mp hu))
          have hcard : ((kerT F K : Set K).toFinset.image (fun u : K => (u ^ (q + 1))⁻¹)).card =
              (kerT F K : Set K).toFinset.card :=
            Finset.card_image_of_injOn (fun x hx y hy h => hpi_kerT_inj (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) h)
          have heq_fin := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          ext z
          conv_rhs => rw [← Set.mem_toFinset, ← heq_fin, Finset.mem_image]
          simp
        ext z
        rw [SetLike.mem_coe, Submodule.mem_map]
        simp only [Set.mem_image, hU_eq, Set.mem_ofPred_eq, LinearMap.mulLeft_apply]
        constructor
        · rintro ⟨v, ⟨u, huT, rfl⟩, rfl⟩
          refine ⟨(u ^ (q + 1))⁻¹, hpi_kerT_mem u (mem_kerT.mpr huT), ?_⟩
          rw [mul_pow, mul_inv]
        · rintro ⟨w, hw, rfl⟩
          have hw' : w ∈ (fun u : K => (u ^ (q + 1))⁻¹) '' (kerT F K : Set K) := by
            rw [hpi_kerT_eq]; exact hw
          rcases hw' with ⟨u, hu, rfl⟩
          exact ⟨lam * u, ⟨u, mem_kerT.mp hu, rfl⟩, by rw [mul_pow, mul_inv]⟩
    · -- `Odd r`, `r ∣ n`, `U = lam * subF F K r`: `V = lam^(-(q+1)) * subF F K r`!
      have hr_pos : 0 < r := by rcases hr_odd with ⟨m, hm⟩; omega
      refine ⟨(subF F K r).map (LinearMap.mulLeft F (lam ^ (q + 1))⁻¹), ?_, ?_⟩
      · have hU_sub : U = (subF F K r).map (LinearMap.mulLeft F lam) := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_eq]
          simp only [LinearMap.mulLeft_apply, mem_subF, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, h⟩; exact ⟨u, hu, h.symm⟩)
        have hlam_inv0 : (lam ^ (q + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hlam0)
        calc Module.finrank F ((subF F K r).map (LinearMap.mulLeft F (lam ^ (q + 1))⁻¹))
            = Module.finrank F (subF F K r) :=
              (Submodule.equivMapOfInjective (LinearMap.mulLeft F (lam ^ (q + 1))⁻¹)
                (mul_right_injective₀ hlam_inv0) (subF F K r)).finrank_eq.symm
          _ = Module.finrank F ((subF F K r).map (LinearMap.mulLeft F lam)) :=
              (Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
                (mul_right_injective₀ hlam0) (subF F K r)).finrank_eq
          _ = Module.finrank F U := by rw [← hU_sub]
      · have hbijr := pow_e_bijOn_subF (F := F) (K := K) (k := 1) (r := r)
          (by decide) hr_pos (by simp [hr_odd])
        ext z
        rw [SetLike.mem_coe, Submodule.mem_map]
        simp only [Set.mem_image, hU_eq, Set.mem_ofPred_eq, LinearMap.mulLeft_apply]
        constructor
        · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨(u ^ (q + 1))⁻¹, subF_inv_mem (subF_pow_mem (mem_subF.mpr hu) _), ?_⟩
          rw [mul_pow, mul_inv]
        · rintro ⟨w, hw, rfl⟩
          have hwinv : w⁻¹ ∈ (subF F K r : Set K) := subF_inv_mem hw
          obtain ⟨u, hu, hwu⟩ := hbijr.surjOn hwinv
          simp only [pow_one] at hwu
          refine ⟨lam * u, ⟨u, mem_subF.mp hu, rfl⟩, ?_⟩
          rw [mul_pow, mul_inv, hwu, inv_inv]

/-! ### Lemma 12 (`bilinear` in arXiv:2612.46533) -/

/-- Part 1 of Lemma 12 (`bilinear` in arXiv:2612.46533):
For any `F`-linear endomorphism `ℓ` of `E` (`n = [E : F] ≥ 2`), there exists `u ∈ E^*`
such that `Tr_{E/F}(ℓ(u) * u^(-(q+1))) = 0`. -/
lemma bilinear_vanishing_exists {E : Type} [Field E] [Fintype E] [Algebra F E]
    (hn2 : 2 ≤ Module.finrank F E) (ℓ : E →ₗ[F] E) :
    ∃ u : E, u ≠ 0 ∧ trSum F E 1 (ℓ u * (u ^ (Fintype.card F + 1))⁻¹) = 0 := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F E
  let e : Module.Basis (Fin n) F E := Module.finBasis F E
  -- Construct `P ∈ MvPolynomial (Fin n) F` of total degree `≤ n - 1 < n` evaluating to
  -- `Algebra.trace F E (ℓ(x) * ∏ t : Fin (n - 2), x^(q^(t + 2)))` where `x = ∑ j, c j • e j`.
  let P : MvPolynomial (Fin n) F :=
    ∑ j : Fin n, ∑ s : Fin (n - 2) → Fin n,
      MvPolynomial.C (Algebra.trace F E
        (ℓ (e j) * ∏ t : Fin (n - 2), (e (s t)) ^ (q ^ (t.1 + 2)))) *
      (MvPolynomial.X j * ∏ t : Fin (n - 2), MvPolynomial.X (s t))
  have hP_deg : P.totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hle : P.totalDegree ≤ n - 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s _ => ?_)
      calc (MvPolynomial.C _ * (MvPolynomial.X j * ∏ t : Fin (n - 2), MvPolynomial.X (s t))).totalDegree
          ≤ (MvPolynomial.C _).totalDegree +
              (MvPolynomial.X j * ∏ t : Fin (n - 2), MvPolynomial.X (s t)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ((MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree +
              (∏ t : Fin (n - 2), (MvPolynomial.X (s t) : MvPolynomial (Fin n) F)).totalDegree) := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
        _ ≤ 1 + ∑ t : Fin (n - 2), (MvPolynomial.X (s t) : MvPolynomial (Fin n) F).totalDegree := by
            rw [zero_add, MvPolynomial.totalDegree_X]
            exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 1
        _ = 1 + (n - 2) := by
            simp only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
        _ = n - 1 := by omega
    omega
  have hP_zero : MvPolynomial.eval (0 : Fin n → F) P = 0 := by
    simp [P]
  have hP_eval : ∀ c : Fin n → F,
      MvPolynomial.eval c P =
        Algebra.trace F E
          (ℓ (∑ j : Fin n, c j • e j) *
            ∏ t : Fin (n - 2), (∑ j : Fin n, c j • e j) ^ (q ^ (t.1 + 2))) := by
    intro c
    set x : E := ∑ j : Fin n, c j • e j
    have hpow : ∀ t : Fin (n - 2), x ^ (q ^ (t.1 + 2)) =
        ∑ i : Fin n, c i • (e i) ^ (q ^ (t.1 + 2)) := by
      intro t
      rw [pow_q_sum (F := F)]
      apply Finset.sum_congr rfl; intro i _
      exact pow_q_smul (F := F) (t.1 + 2) (c i) (e i)
    change MvPolynomial.eval c P = Algebra.trace F E (ℓ x * ∏ t : Fin (n - 2), x ^ (q ^ (t.1 + 2)))
    simp_rw [hpow, Fintype.prod_sum]
    rw [show ℓ x = ∑ j : Fin n, c j • ℓ (e j) by simp [x, map_sum, map_smul],
      Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_prod]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro s _
    have hprod_smul : (∏ t : Fin (n - 2), c (s t) • (e (s t)) ^ (q ^ (t.1 + 2))) =
        (∏ t : Fin (n - 2), c (s t)) • (∏ t : Fin (n - 2), (e (s t)) ^ (q ^ (t.1 + 2))) := by
      simp_rw [Algebra.smul_def]; rw [Finset.prod_mul_distrib, map_prod]
    rw [hprod_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  -- Apply Chevalley–Warning (`char_dvd_card_solutions 2`): `2 ∣ card {c // eval c P = 0}`.
  have h2dvd : 2 ∣ Fintype.card {c : Fin n → F // MvPolynomial.eval c P = 0} :=
    char_dvd_card_solutions 2 hP_deg
  have hpos : 0 < Fintype.card {c : Fin n → F // MvPolynomial.eval c P = 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hP_zero⟩⟩
  have hge2 : 2 ≤ Fintype.card {c : Fin n → F // MvPolynomial.eval c P = 0} :=
    Nat.le_of_dvd hpos h2dvd
  have hne_sub : ∃ c : Fin n → F, c ≠ 0 ∧ MvPolynomial.eval c P = 0 := by
    by_contra hall; push Not at hall
    have hle1 : Fintype.card {c : Fin n → F // MvPolynomial.eval c P = 0} ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      apply Subtype.ext
      have h1 : c₁ = 0 := by by_contra h; exact hall c₁ h hc₁
      have h2 : c₂ = 0 := by by_contra h; exact hall c₂ h hc₂
      change c₁ = c₂; rw [h1, h2]
    omega
  obtain ⟨c, hc0, hcP⟩ := hne_sub
  set u : E := ∑ j : Fin n, c j • e j
  have hu0 : u ≠ 0 := by
    intro h0
    have hall := Fintype.linearIndependent_iff.mp e.linearIndependent c h0
    exact hc0 (funext hall)
  refine ⟨u, hu0, ?_⟩
  -- Relate `∏ t : Fin (n - 2), u^(q^(t+2))` to `N_u * (u^(q+1))⁻¹` where `N_u ∈ subF F E 1 \ {0}`.
  set N : E := u ^ (∑ i ∈ Finset.range n, q ^ i)
  have hN0 : N ≠ 0 := pow_ne_zero _ hu0
  have hN_sub1 : N ∈ subF F E 1 := by
    rw [mem_subF, pow_one]
    have hsum_shift : (∑ i ∈ Finset.range n, q ^ i) * q + 1 =
        (∑ i ∈ Finset.range n, q ^ i) + q ^ n := by
      rw [Finset.sum_mul]
      have h1 : (∑ i ∈ Finset.range n, q ^ i * q) = ∑ i ∈ Finset.range n, q ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ => (pow_succ q i).symm
      rw [h1]
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero]; ring
    apply mul_right_cancel₀ hu0
    calc N ^ q * u = u ^ ((∑ i ∈ Finset.range n, q ^ i) * q + 1) := by
          rw [← pow_mul, ← pow_succ]
      _ = u ^ ((∑ i ∈ Finset.range n, q ^ i) + q ^ n) := by rw [hsum_shift]
      _ = N * u ^ (q ^ n) := by rw [pow_add]
      _ = N * u := by rw [pow_card_K_eq_self (F := F) (K := E)]
  obtain ⟨a, ha⟩ := (mem_subF_one_iff N).mp hN_sub1
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at ha; exact hN0 ha.symm
  have hprod_eq : (∏ t : Fin (n - 2), u ^ (q ^ (t.1 + 2))) = N * (u ^ (q + 1))⁻¹ := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hexp : (∑ t : Fin (n - 2), q ^ (t.1 + 2)) + (q + 1) = ∑ i ∈ Finset.range n, q ^ i := by
      have hsplit : (∑ i ∈ Finset.range n, q ^ i) =
          1 + q + ∑ t ∈ Finset.range (n - 2), q ^ (t + 2) := by
        obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [hm, Nat.add_sub_cancel, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero]; ring
      rw [hsplit, Fin.sum_univ_eq_sum_range (fun t => q ^ (t + 2)) (n - 2)]
      ring
    apply mul_right_cancel₀ (pow_ne_zero (q + 1) hu0)
    rw [← pow_add, hexp, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one]
  rw [hP_eval c, hprod_eq, ← mul_assoc, mul_comm (ℓ u) N, mul_assoc, ← ha, ← Algebra.smul_def,
    map_smul, smul_eq_mul] at hcP
  have htr0 : Algebra.trace F E (ℓ u * (u ^ (q + 1))⁻¹) = 0 :=
    (mul_eq_zero.mp hcP).resolve_left ha0
  rw [trSum_one_eq_algebraMap_trace, htr0, map_zero]

/-- Base-`q` value of a digit vector `d : Fin n → ℕ`. -/
private def baseQVal (q n : ℕ) (d : Fin n → ℕ) : ℕ :=
  ∑ t : Fin n, d t * q ^ t.1

private lemma mod_add_sub_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a + b) % n + n - b) % n = a := by
  by_cases h : a + b < n
  · rw [Nat.mod_eq_of_lt h, show a + b + n - b = a + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  · have hmod : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a + b - n + n - b = a by omega, Nat.mod_eq_of_lt ha]

private lemma mod_add_left_cancel {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have hn : 0 < n := by omega
  have h1 : ((a + c) % n + (n - c % n)) % n = ((b + c) % n + (n - c % n)) % n := by rw [h]
  have hsimp : ∀ x < n, ((x + c) % n + (n - c % n)) % n = x := fun x hx => by
    have hc : c % n < n := Nat.mod_lt c hn
    have heq : (x + c) % n = (x + c % n) % n := by
      rw [Nat.add_mod, Nat.add_mod x (c % n), Nat.mod_mod]
    rw [heq, show (x + c % n) % n + (n - c % n) = (x + c % n) % n + n - c % n by omega]
    exact mod_add_sub_cancel hx hc
  rw [hsimp a ha, hsimp b hb] at h1
  exact h1

private lemma baseQVal_lt_pow {q n : ℕ} (hq : 1 < q) {d : Fin n → ℕ}
    (hd : ∀ t : Fin n, d t < q) : baseQVal q n d < q ^ n := by
  unfold baseQVal
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : (∑ t : Fin n, d t.castSucc * q ^ t.1) < q ^ n :=
      ih (d := fun t : Fin n => d t.castSucc) (fun t => hd t.castSucc)
    have hlast : d (Fin.last n) ≤ q - 1 := Nat.le_sub_one_of_lt (hd _)
    have h1 : d (Fin.last n) * q ^ n ≤ (q - 1) * q ^ n := Nat.mul_le_mul_right _ hlast
    have h2 : (q - 1) * q ^ n + q ^ n = q ^ n * q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)), mul_comm]
    omega

private lemma baseQVal_injective {q n : ℕ} (hq : 1 < q) {d₁ d₂ : Fin n → ℕ}
    (h₁ : ∀ t, d₁ t < q) (h₂ : ∀ t, d₂ t < q) (heq : baseQVal q n d₁ = baseQVal q n d₂) :
    d₁ = d₂ := by
  induction n with
  | zero => ext t; exact Fin.elim0 t
  | succ n ih =>
    unfold baseQVal at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hlt1 := baseQVal_lt_pow hq (fun t : Fin n => h₁ t.castSucc)
    have hlt2 := baseQVal_lt_pow hq (fun t : Fin n => h₂ t.castSucc)
    unfold baseQVal at hlt1 hlt2
    have hlast : d₁ (Fin.last n) = d₂ (Fin.last n) := by
      have hdiv := congrArg (· / q ^ n) heq
      have hqn_pos : 0 < q ^ n := pow_pos (by omega) n
      rw [Nat.add_mul_div_right _ _ hqn_pos, Nat.add_mul_div_right _ _ hqn_pos,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, zero_add, zero_add] at hdiv
      exact hdiv
    have hlo : (∑ t : Fin n, d₁ t.castSucc * q ^ t.1) = ∑ t : Fin n, d₂ t.castSucc * q ^ t.1 := by
      rw [hlast] at heq; exact Nat.add_right_cancel heq
    have hprev := ih (fun t => h₁ t.castSucc) (fun t => h₂ t.castSucc) hlo
    ext t
    refine Fin.lastCases hlast (fun i => congrFun hprev i) t

private lemma baseQVal_lt_pow_sub_one {q n : ℕ} (hq : 1 < q) {d : Fin n → ℕ}
    (hd : ∀ t : Fin n, d t < q) (hstrict : ∃ t₀ : Fin n, d t₀ < q - 1) :
    baseQVal q n d < q ^ n - 1 := by
  have hle : baseQVal q n d < q ^ n := baseQVal_lt_pow hq hd
  suffices hne : baseQVal q n d ≠ q ^ n - 1 by omega
  intro heq
  obtain ⟨t₀, ht₀⟩ := hstrict
  have hall : baseQVal q n (fun _ => q - 1) = q ^ n - 1 := by
    unfold baseQVal
    dsimp only
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => q ^ i) n]
    have hgeom : ∀ m : ℕ, (q - 1) * ∑ i ∈ Finset.range m, q ^ i = q ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ, Nat.sub_mul, one_mul, mul_comm q (q ^ k)]
        have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
        have h2 : q ^ k ≤ q ^ k * q := Nat.le_mul_of_pos_right _ (by omega)
        omega
    exact hgeom n
  have hd_eq := baseQVal_injective hq hd (fun _ => by omega) (heq.trans hall.symm)
  have := congrFun hd_eq t₀
  omega

/-- Cyclic right-shift of a digit vector by `j`. -/
private def rotDigits {n : ℕ} (d : Fin n → ℕ) (j : ℕ) : Fin n → ℕ :=
  fun t => d ⟨(t.1 + n - j % n) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; rw [h] at t; exact Fin.elim0 t))⟩

private lemma baseQVal_rotDigits_one {q n : ℕ} (hq : 1 < q) (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ t, d t < q) (hstrict : ∃ t₀, d t₀ < q - 1) :
    baseQVal q n (rotDigits d 1) = (baseQVal q n d * q) % (q ^ n - 1) := by
  have hlt : baseQVal q n (rotDigits d 1) < q ^ n - 1 := by
    apply baseQVal_lt_pow_sub_one hq (fun t => hd _)
    obtain ⟨t₀, ht₀⟩ := hstrict
    refine ⟨⟨(t₀.1 + 1 % n) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have hidx : ((t₀.1 + 1 % n) % n + n - 1 % n) % n = t₀.1 :=
      mod_add_sub_cancel t₀.2 (Nat.mod_lt 1 (by omega))
    change d ⟨((t₀.1 + 1 % n) % n + n - 1 % n) % n, _⟩ < q - 1
    convert ht₀ using 2; exact Fin.ext hidx
  have hmod_eq : baseQVal q n d * q = baseQVal q n (rotDigits d 1) + d ⟨n - 1, by omega⟩ * (q ^ n - 1) := by
    unfold baseQVal
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun t : Fin (m + 1) => rotDigits d 1 t * q ^ t.1),
      add_mul, Finset.sum_mul]
    have h0 : rotDigits d 1 0 = d ⟨m, by omega⟩ := by
      unfold rotDigits; congr 1; apply Fin.ext; dsimp only
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [Fin.val_zero, Nat.mod_eq_of_lt (show 1 < m + 1 by omega), zero_add,
          Nat.add_sub_cancel, Nat.mod_eq_of_lt (show m < m + 1 by omega)]
    have hsucc : ∀ i : Fin m, rotDigits d 1 i.succ = d i.castSucc := by
      intro i
      unfold rotDigits; congr 1; apply Fin.ext; dsimp only
      have hi := i.2
      by_cases hm : m = 0
      · omega
      · simp only [Fin.val_succ, Fin.val_castSucc, Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
        rw [show i.1 + 1 + (m + 1) - 1 = i.1 + (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h0, hsucc, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_last,
      Fin.val_castSucc, Nat.add_sub_cancel]
    have hsum : (∑ i : Fin m, d i.castSucc * q ^ i.1 * q) =
        ∑ i : Fin m, d i.castSucc * q ^ (i.1 + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
    rw [hsum]
    have h1 : d ⟨m, by omega⟩ * q ^ m * q = d ⟨m, by omega⟩ + d ⟨m, by omega⟩ * (q ^ (m + 1) - 1) := by
      rw [mul_assoc, ← pow_succ, Nat.mul_sub_left_distrib, mul_one,
        Nat.add_sub_cancel' (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))]
    have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast_eq] at h1 ⊢
    omega
  rw [hmod_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma baseQVal_rotDigits {q n : ℕ} (hq : 1 < q) (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ t, d t < q) (hstrict : ∃ t₀, d t₀ < q - 1) (j : ℕ) :
    baseQVal q n (rotDigits d j) = (baseQVal q n d * q ^ j) % (q ^ n - 1) := by
  induction j with
  | zero =>
    have hrot0 : rotDigits d 0 = d := by
      ext t; simp only [rotDigits, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt t.2, Fin.eta]
    rw [hrot0, pow_zero, mul_one, Nat.mod_eq_of_lt (baseQVal_lt_pow_sub_one hq hd hstrict)]
  | succ j ih =>
    have hcomp : rotDigits d (j + 1) = rotDigits (rotDigits d j) 1 := by
      ext t
      unfold rotDigits; congr 1; apply Fin.ext; dsimp only
      have hpos : 0 < n := by omega
      apply mod_add_left_cancel (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) (c := j + 1)
      have hL : ((t.1 + n - (j + 1) % n) % n + (j + 1)) % n = t.1 % n := by
        have hJ : (j + 1) % n < n := Nat.mod_lt _ hpos
        calc ((t.1 + n - (j + 1) % n) % n + (j + 1)) % n
            = ((t.1 + n - (j + 1) % n) + (j + 1)) % n := Nat.mod_add_mod _ _ _
          _ = ((t.1 + n - (j + 1) % n) % n + (j + 1) % n) % n := Nat.add_mod _ _ _
          _ = ((t.1 + n - (j + 1) % n) + (j + 1) % n) % n := Nat.mod_add_mod _ _ _
          _ = (t.1 + n) % n := by rw [Nat.sub_add_cancel (by omega)]
          _ = t.1 % n := Nat.add_mod_right _ _
      have hR : (((t.1 + n - 1 % n) % n + n - j % n) % n + (j + 1)) % n = t.1 % n := by
        have h1lt : 1 % n < n := Nat.mod_lt 1 hpos
        have hJ : j % n < n := Nat.mod_lt j hpos
        have hstep1 : (((t.1 + n - 1 % n) % n + n - j % n) % n + (j + 1)) % n =
            ((t.1 + n - 1 % n) % n + (n - j % n) + (j + 1)) % n := by
          rw [show (t.1 + n - 1 % n) % n + n - j % n = (t.1 + n - 1 % n) % n + (n - j % n) by omega,
            Nat.mod_add_mod]
        have hstep2 : ((t.1 + n - 1 % n) % n + (n - j % n) + (j + 1)) % n =
            ((t.1 + n - 1 % n) + ((n - j % n) + (j + 1))) % n := by
          rw [add_assoc, Nat.mod_add_mod]
        rw [hstep1, hstep2, ← add_assoc]
        have hadd : (t.1 + n - 1 % n + (n - j % n) + (j + 1)) % n =
            (t.1 + n - 1 % n + (n - j % n) + (j % n + 1 % n)) % n := by
          rw [Nat.add_mod _ (j + 1), Nat.add_mod _ (j % n + 1 % n), Nat.add_mod j 1]
        rw [hadd, show t.1 + n - 1 % n + (n - j % n) + (j % n + 1 % n) = t.1 + 2 * n by omega,
          Nat.add_mul_mod_self_right]
      exact hL.trans hR.symm
    have hstrict_j : ∃ t₀, rotDigits d j t₀ < q - 1 := by
      obtain ⟨t₀, ht₀⟩ := hstrict
      refine ⟨⟨(t₀.1 + j % n) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
      change d ⟨((t₀.1 + j % n) % n + n - j % n) % n, _⟩ < q - 1
      have hidx : ((t₀.1 + j % n) % n + n - j % n) % n = t₀.1 :=
        mod_add_sub_cancel t₀.2 (Nat.mod_lt j (by omega))
      convert ht₀ using 2; exact Fin.ext hidx
    have hd_j : ∀ t, rotDigits d j t < q := fun t => hd _
    rw [hcomp, baseQVal_rotDigits_one hq hn hd_j hstrict_j, ih,
      pow_succ, ← mul_assoc, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Part 2 of Lemma 12 (`bilinear` in arXiv:2612.46533):
When `n ≥ 2` and `(q ≠ 2 ∨ n ≠ 4)`, `Tr_{E/F}(ℓ(u) * u^(-(q+1))) = 0` for all `u ∈ E^*`
iff `∃ c ∈ E, ∀ u, ℓ(u) = c^q * u + c * u^q`. -/
lemma bilinear_vanishing_all_iff {E : Type} [Field E] [Fintype E] [Algebra F E]
    (hn2 : 2 ≤ Module.finrank F E)
    (hne24 : Fintype.card F ≠ 2 ∨ Module.finrank F E ≠ 4)
    (ℓ : E →ₗ[F] E) :
    (∀ u : E, u ≠ 0 → trSum F E 1 (ℓ u * (u ^ (Fintype.card F + 1))⁻¹) = 0) ↔
      ∃ c : E, ∀ u : E, ℓ u = c ^ Fintype.card F * u + c * u ^ Fintype.card F := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F E
  have hq1 : 1 < q := one_lt_card_F (F := F)
  have hqpos : 0 < q := card_F_pos (F := F)
  constructor
  · intro hall
    obtain ⟨a, ha_eq, _⟩ := exists_unique_qLinear_poly (F := F) (K := E) ℓ
    -- Define the digit vectors `dig i` (`1 ≤ i < n`) and exponents `E_exp i`.
    let dig : (i : ℕ) → Fin n → ℕ := fun i t =>
      if i = 1 then
        if t.1 = 0 then q - 2 else q - 1
      else
        if t.1 = 0 then q - 1
        else if t.1 = 1 then q - 2
        else if t.1 < i then q - 1
        else 0
    have hdig_lt : ∀ i, 1 ≤ i → i < n → ∀ t, dig i t < q := by
      intro i _ _ t; simp only [dig]; split_ifs <;> omega
    have hdig_strict : ∀ i, 1 ≤ i → i < n → ∃ t₀ : Fin n, dig i t₀ < q - 1 := by
      intro i hi1 hin
      by_cases h1 : i = 1
      · refine ⟨⟨0, by omega⟩, ?_⟩; simp [dig, h1]; omega
      · refine ⟨⟨1, by omega⟩, ?_⟩; simp [dig, h1]; omega
    have hdig_val : ∀ i, 1 ≤ i → i < n →
        baseQVal q n (dig i) = if i = 1 then q ^ n - 2 else q ^ i - q - 1 := by
      intro i hi1 hin
      unfold baseQVal
      have hgeom : ∀ m : ℕ, (∑ t ∈ Finset.range m, (q - 1) * q ^ t) = q ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ, Nat.sub_mul, one_mul, mul_comm q (q ^ k)]
          have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hqpos
          have h2 : q ^ k ≤ q ^ k * q := Nat.le_mul_of_pos_right _ hqpos
          omega
      by_cases h1 : i = 1
      · subst h1
        rw [ite_eq_left rfl]
        have hsum_all : (∑ t : Fin n, dig 1 t * q ^ t.1) + 1 = ∑ t : Fin n, (q - 1) * q ^ t.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
          have hrest : (∑ t ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, dig 1 t * q ^ t.1) =
              ∑ t ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, (q - 1) * q ^ t.1 := by
            apply Finset.sum_congr rfl; intro t ht
            have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
            simp [dig, ht0]
          rw [hrest]; simp only [dig, ↓reduceIte, pow_zero, mul_one]; omega
        have hall_eq : (∑ t : Fin n, (q - 1) * q ^ t.1) = q ^ n - 1 := by
          rw [Fin.sum_univ_eq_sum_range (fun t => (q - 1) * q ^ t) n, hgeom]
        have hqn2 : 2 ≤ q ^ n := by
          have hle := Nat.pow_le_pow_right hqpos (show 1 ≤ n by omega); simp only [pow_one] at hle; omega
        omega
      · rw [ite_eq_right h1]
        have hi2 : 2 ≤ i := by omega
        have hsum_eq : (∑ t : Fin n, dig i t * q ^ t.1) + q = ∑ t ∈ Finset.range i, (q - 1) * q ^ t := by
          have hfin_r : (∑ t : Fin n, dig i t * q ^ t.1) =
              ∑ t ∈ Finset.range n, (if h : t < n then dig i ⟨t, h⟩ else 0) * q ^ t := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro t _; simp [t.2]
          rw [hfin_r]
          have hsplit : (∑ t ∈ Finset.range n, (if h : t < n then dig i ⟨t, h⟩ else 0) * q ^ t) =
              ∑ t ∈ Finset.range i, (if h : t < n then dig i ⟨t, h⟩ else 0) * q ^ t := by
            have hle : i ≤ n := by omega
            rw [← Finset.sum_subset (Finset.range_mono hle)]
            intro t ht hti
            rw [Finset.mem_range] at ht hti
            simp only [ht, ↓reduceDIte, dig, h1, ↓reduceIte]
            split_ifs <;> omega
          rw [hsplit]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show 1 < i by omega)),
            ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show 1 < i by omega))]
          have hrest : (∑ t ∈ (Finset.range i).erase 1, (if h : t < n then dig i ⟨t, h⟩ else 0) * q ^ t) =
              ∑ t ∈ (Finset.range i).erase 1, (q - 1) * q ^ t := by
            apply Finset.sum_congr rfl; intro t ht
            have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
            have hti : t < i := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
            simp only [show t < n by omega, ↓reduceDIte, dig, h1, ↓reduceIte, ht1, hti]
            split_ifs <;> rfl
          rw [hrest]
          simp only [show 1 < n by omega, ↓reduceDIte, dig, h1, ↓reduceIte, one_ne_zero, pow_one]
          have : (q - 2) * q + q = (q - 1) * q := by zify [show 2 ≤ q by omega, show 1 ≤ q by omega]; ring
          omega
        rw [hgeom i] at hsum_eq
        have hqi : q + 1 ≤ q ^ i := by
          have := Nat.pow_le_pow_right hqpos hi2; nlinarith
        omega
    -- Digit sum of `dig i` is `n*(q-1) - 1` if `i = 1`, else `i*(q-1) - 1`.
    have hdig_sum : ∀ i, 1 ≤ i → i < n →
        (∑ t : Fin n, dig i t) = (if i = 1 then n else i) * (q - 1) - 1 := by
      intro i hi1 hin
      by_cases h1 : i = 1
      · subst h1; simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
        have hrest : (∑ t ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, dig 1 t) =
            (n - 1) * (q - 1) := by
          have h1' : ∀ t ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩, dig 1 t = q - 1 := by
            intro t ht; simp [dig, show t.1 ≠ 0 from fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)]
          rw [Finset.sum_congr rfl h1', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hrest]; simp only [dig, ↓reduceIte]
        have h1le : 1 ≤ n * (q - 1) := Nat.mul_pos (by omega) (by omega)
        zify [show 1 ≤ n by omega, show 2 ≤ q by omega, show 1 ≤ q by omega, h1le]; ring
      · rw [ite_eq_right h1]
        have hi2 : 2 ≤ i := by omega
        have hsum_range : (∑ t : Fin n, dig i t) =
            ∑ t ∈ Finset.range i, if h : t < n then dig i ⟨t, h⟩ else 0 := by
          have hfin_r : (∑ t : Fin n, dig i t) =
              ∑ t ∈ Finset.range n, if h : t < n then dig i ⟨t, h⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl; intro t _; simp [t.2]
          rw [hfin_r, ← Finset.sum_subset (Finset.range_mono (show i ≤ n by omega))]
          intro t ht hti
          rw [Finset.mem_range] at ht hti
          simp only [ht, ↓reduceDIte, dig, h1, ↓reduceIte]
          split_ifs <;> omega
        rw [hsum_range, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show 1 < i by omega))]
        have hrest : (∑ t ∈ (Finset.range i).erase 1, if h : t < n then dig i ⟨t, h⟩ else 0) = (i - 1) * (q - 1) := by
          have h1' : ∀ t ∈ (Finset.range i).erase 1, (if h : t < n then dig i ⟨t, h⟩ else 0) = q - 1 := by
            intro t ht
            have ht1 := (Finset.mem_erase.mp ht).1
            have hti := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
            simp only [show t < n by omega, ↓reduceDIte, dig, h1, ↓reduceIte, ht1, hti]; split_ifs <;> rfl
          rw [Finset.sum_congr rfl h1', Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_range.mpr (show 1 < i by omega)),
            Finset.card_range, smul_eq_mul]
        rw [hrest]; simp only [show 1 < n by omega, ↓reduceDIte, dig, h1, ↓reduceIte, one_ne_zero]
        have h1le : 1 ≤ i * (q - 1) := Nat.mul_pos (by omega) (by omega)
        zify [show 2 ≤ i by omega, show 1 ≤ i by omega, show 2 ≤ q by omega, show 1 ≤ q by omega, h1le]; ring
    -- Prove `(i, j) ↦ baseQVal q n (rotDigits (dig i) j.1)` is injective on `(Finset.Ico 1 n) × Fin n`!
    have hexp_inj : ∀ i₁ ∈ Finset.Ico 1 n, ∀ j₁ : Fin n,
        ∀ i₂ ∈ Finset.Ico 1 n, ∀ j₂ : Fin n,
        baseQVal q n (rotDigits (dig i₁) j₁.1) = baseQVal q n (rotDigits (dig i₂) j₂.1) →
        i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ hi₁ j₁ i₂ hi₂ j₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      have hrot_eq : rotDigits (dig i₁) j₁.1 = rotDigits (dig i₂) j₂.1 :=
        baseQVal_injective hq1 (fun _ => hdig_lt i₁ hi₁.1 hi₁.2 _) (fun _ => hdig_lt i₂ hi₂.1 hi₂.2 _) heq
      -- Step 1: Compare digit sums (rotation is a bijection on `Fin n`, so preserves `∑ t, d t`).
      have hrot_sum : ∀ (d : Fin n → ℕ) (j : ℕ), (∑ t : Fin n, rotDigits d j t) = ∑ t : Fin n, d t := by
        intro d j
        refine Finset.sum_bij (fun t _ => ⟨(t.1 + n - j % n) % n, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          have h := congrArg Fin.val hab
          have hJ : j % n < n := Nat.mod_lt j (by omega)
          apply Fin.ext
          have h1 : (a.1 + (n - j % n)) % n = (b.1 + (n - j % n)) % n := by
            dsimp only at h; convert h using 2 <;> omega
          exact mod_add_left_cancel a.2 b.2 h1
        · intro y _
          refine ⟨⟨(y.1 + j % n) % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only
          exact mod_add_sub_cancel y.2 (Nat.mod_lt j (by omega))
        · intro _ _; rfl
      have hsum_eq : (if i₁ = 1 then n else i₁) * (q - 1) - 1 =
          (if i₂ = 1 then n else i₂) * (q - 1) - 1 := by
        rw [← hdig_sum i₁ hi₁.1 hi₁.2, ← hdig_sum i₂ hi₂.1 hi₂.2,
          ← hrot_sum (dig i₁) j₁.1, ← hrot_sum (dig i₂) j₂.1, hrot_eq]
      have hi_eq : i₁ = i₂ := by
        have hqsub : 1 ≤ q - 1 := by omega
        have hn_pos : 1 ≤ n * (q - 1) := Nat.mul_pos (by omega) hqsub
        have hi1_pos : 1 ≤ i₁ * (q - 1) := Nat.mul_pos (by omega) hqsub
        have hi2_pos : 1 ≤ i₂ * (q - 1) := Nat.mul_pos (by omega) hqsub
        split_ifs at hsum_eq with h1 h2 h2
        · rw [h1, h2]
        · have : n * (q - 1) = i₂ * (q - 1) := by omega
          have : n = i₂ := Nat.eq_of_mul_eq_mul_right hqsub this
          omega
        · have : i₁ * (q - 1) = n * (q - 1) := by omega
          have : i₁ = n := Nat.eq_of_mul_eq_mul_right hqsub this
          omega
        · have : i₁ * (q - 1) = i₂ * (q - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right hqsub this
      subst hi_eq
      refine ⟨rfl, ?_⟩
      -- Step 2: `rotDigits (dig i₁) j₁.1 = rotDigits (dig i₁) j₂.1` ⇒ `j₁ = j₂`!
      by_contra hj_ne
      set s : ℕ := (j₁.1 + n - j₂.1) % n
      have hs_pos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        have hj1 := j₁.2; have hj2 := j₂.2
        have : j₁.1 = j₂.1 := by
          by_cases hle : j₂.1 ≤ j₁.1
          · have : j₁.1 + n - j₂.1 = (j₁.1 - j₂.1) + n := by omega
            simp only [s, this, Nat.add_mod_right, Nat.mod_eq_of_lt (show j₁.1 - j₂.1 < n by omega)] at hs0
            omega
          · simp only [s, Nat.mod_eq_of_lt (show j₁.1 + n - j₂.1 < n by omega)] at hs0
            omega
        exact hj_ne (Fin.ext this)
      have hs_lt : s < n := Nat.mod_lt _ (by omega)
      -- Shift invariance: `∀ t : Fin n, dig i₁ t = dig i₁ ⟨(t.1 + s) % n, _⟩`.
      have hshift : ∀ t : Fin n, dig i₁ t = dig i₁ ⟨(t.1 + s) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro t
        have hpt := congrFun hrot_eq ⟨(t.1 + j₁.1) % n, Nat.mod_lt _ (by omega)⟩
        simp only [rotDigits, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hpt
        have hL : ((t.1 + j₁.1) % n + n - j₁.1) % n = t.1 :=
          mod_add_sub_cancel t.2 j₁.2
        have hR : ((t.1 + j₁.1) % n + n - j₂.1) % n = (t.1 + s) % n := by
          have ht := t.2; have hj1 := j₁.2; have hj2 := j₂.2
          -- Both equal `(t.1 + j₁.1 + (n - j₂.1)) % n`.
          have hA : ((t.1 + j₁.1) % n + n - j₂.1) % n = (t.1 + j₁.1 + (n - j₂.1)) % n := by
            have : (t.1 + j₁.1) % n + n - j₂.1 = (t.1 + j₁.1) % n + (n - j₂.1) := by omega
            rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hB : (t.1 + s) % n = (t.1 + j₁.1 + (n - j₂.1)) % n := by
            simp only [s]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [hA, hB]
        convert hpt using 2
        · exact Fin.ext hL.symm
        · exact Fin.ext hR.symm
      -- Split `q ≥ 3` vs `q = 2` (with `n ≠ 4`)!
      by_cases hq3 : 3 ≤ q
      · -- Unique digit `q - 2` at `t = 0` (if `i₁ = 1`) or `t = 1` (if `i₁ ≥ 2`).
        by_cases h1 : i₁ = 1
        · have h0 := hshift ⟨0, by omega⟩
          simp only [dig, h1, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hs_lt, hs_pos.ne'] at h0
          omega
        · have h0 := hshift ⟨1, by omega⟩
          have hne1 : (1 + s) % n ≠ 1 := by
            intro h
            by_cases hlt : 1 + s < n
            · rw [Nat.mod_eq_of_lt hlt] at h; omega
            · have : 1 + s = n := by omega
              rw [this, Nat.mod_self] at h; omega
          simp only [dig, h1, ↓reduceIte, one_ne_zero, hne1] at h0
          split_ifs at h0 <;> omega
      · -- `q = 2` and `n ≠ 4`:
        have hq2 : q = 2 := by omega
        have hn_ne4 : n ≠ 4 := hne24.resolve_left (by omega)
        by_cases h1 : i₁ = 1
        · -- Unique `0` at `t = 0`.
          have h0 := hshift ⟨0, by omega⟩
          simp only [dig, h1, hq2, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hs_lt, hs_pos.ne'] at h0
          omega
        · by_cases h2 : i₁ = 2
          · -- Unique `1` at `t = 0`.
            have h0 := hshift ⟨0, by omega⟩
            simp only [dig, h2, hq2, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hs_lt, hs_pos.ne'] at h0
            split_ifs at h0; omega
          · -- `3 ≤ i₁ < n` (so `n ≥ 5`, since `n ≠ 4`): 4-point evaluation!
            have hi3 : 3 ≤ i₁ := by omega
            have hn5 : 5 ≤ n := by omega
            -- `t = 0`: `dig i₁ 0 = 1` ⇒ `dig i₁ s = 1` ⇒ `2 ≤ s ∧ s < i₁`.
            have ht0 := hshift ⟨0, by omega⟩
            simp only [dig, h1, hq2, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hs_lt, hs_pos.ne'] at ht0
            have hs_ge2 : 2 ≤ s ∧ s < i₁ := by
              split_ifs at ht0; omega
            -- `t = n - 1`: `dig i₁ (n - 1) = 0` ⇒ `dig i₁ (s - 1) = 0` ⇒ `s = 2`.
            have htn1 := hshift ⟨n - 1, by omega⟩
            have hmod_n1 : (n - 1 + s) % n = s - 1 := by
              have : n - 1 + s = (s - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [dig, h1, hq2, hmod_n1, ↓reduceIte] at htn1
            have hs_eq2 : s = 2 := by
              have hne0 : n - 1 ≠ 0 := by omega
              have hne1 : n - 1 ≠ 1 := by omega
              have hnotlt : ¬ n - 1 < i₁ := by omega
              simp only [hne0, hne1, hnotlt, ↓reduceIte] at htn1
              split_ifs at htn1 <;> omega
            -- `t = 1`: `dig i₁ 1 = 0` ⇒ `dig i₁ 3 = 0` ⇒ `i₁ = 3`.
            have ht1 := hshift ⟨1, by omega⟩
            have hmod_1 : (1 + s) % n = 3 := by rw [hs_eq2, Nat.mod_eq_of_lt (by omega)]
            have hL1 : dig i₁ ⟨1, by omega⟩ = 0 := by simp [dig, h1, hq2]
            have hR1 : dig i₁ ⟨(1 + s) % n, Nat.mod_lt _ (by omega)⟩ = if 3 < i₁ then 1 else 0 := by
              simp [dig, h1, hq2, hmod_1]
            rw [hL1, hR1] at ht1
            have hi_eq3 : i₁ = 3 := by
              split_ifs at ht1; omega
            -- `t = 2`: `dig 3 2 = 1` ⇒ `dig 3 4 = 1`, contradiction!
            have ht2 := hshift ⟨2, by omega⟩
            have hmod_2 : (2 + s) % n = 4 := by rw [hs_eq2, Nat.mod_eq_of_lt (by omega)]
            have hL2 : dig 3 ⟨2, by omega⟩ = 1 := by simp [dig, hq2]
            have hR2 : dig 3 ⟨(2 + s) % n, Nat.mod_lt _ (by omega)⟩ = 0 := by
              simp [dig, hq2, hmod_2]
            rw [hi_eq3, hL2, hR2] at ht2
            omega
    -- Build polynomial `P : Polynomial E` of degree `< q^n - 1` evaluating to `trSum 1 (ℓ u * (u^(q+1))⁻¹)` for `u ≠ 0`!
    let coeffA : ℕ → E := fun i =>
      if h : i < n then
        if i = 1 then a ⟨0, by omega⟩ ^ (q ^ (n - 1)) + a ⟨1, by omega⟩ else a ⟨i, h⟩
      else 0
    set P : Polynomial E :=
      ∑ i ∈ Finset.Ico 1 n, ∑ j : Fin n,
        Polynomial.C (coeffA i ^ (q ^ j.1)) * Polynomial.X ^ (baseQVal q n (rotDigits (dig i) j.1))
    have hP_deg_lt : P.natDegree < q ^ n - 1 := by
      have hpos : 0 < q ^ n - 1 := by
        have hle := Nat.pow_le_pow_right hqpos (show 1 ≤ n by omega); simp only [pow_one] at hle; omega
      apply natDegree_sum_lt_of_forall_lt _ _ hpos
      intro i hi
      apply natDegree_sum_lt_of_forall_lt _ _ hpos
      intro j _
      rw [Finset.mem_Ico] at hi
      apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
      rw [baseQVal_rotDigits hq1 (by omega) (hdig_lt i hi.1 hi.2) (hdig_strict i hi.1 hi.2)]
      exact Nat.mod_lt _ hpos
    have hP_eval : ∀ u : E, u ≠ 0 → P.eval u = trSum F E 1 (ℓ u * (u ^ (q + 1))⁻¹) := by
      intro u hu0
      have hu_qn1 : u ^ (q ^ n - 1) = 1 := by
        apply mul_right_cancel₀ hu0
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n q hqpos), one_mul]
        exact pow_card_K_eq_self (F := F) (K := E) u
      have hpow_mod : ∀ m : ℕ, u ^ (m % (q ^ n - 1)) = u ^ m := by
        intro m
        conv_rhs => rw [← Nat.div_add_mod m (q ^ n - 1)]
        rw [pow_add, pow_mul, hu_qn1, one_pow, one_mul]
      -- Simplify `trSum 1 (ℓ u * (u^(q+1))⁻¹)`.
      have htr_eq : trSum F E 1 (ℓ u * (u ^ (q + 1))⁻¹) =
          ∑ i ∈ Finset.Ico 1 n, trSum F E 1 (coeffA i * u ^ (baseQVal q n (dig i))) := by
        rw [ha_eq u, Finset.sum_mul, map_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
        have hterm0 : trSum F E 1 (a ⟨0, by omega⟩ * u ^ (q ^ 0) * (u ^ (q + 1))⁻¹) =
            trSum F E 1 (a ⟨0, by omega⟩ ^ (q ^ (n - 1)) * u⁻¹) := by
          have htr_pow : ∀ k : ℕ, ∀ y : E, trSum F E 1 (y ^ (q ^ k)) = trSum F E 1 y := by
            intro k
            induction k with
            | zero => intro y; simp
            | succ k ih =>
              intro y
              rw [pow_succ, pow_mul, trSum_one_pow_q, ih]
          rw [← htr_pow (n - 1)]
          congr 1
          rw [pow_zero, pow_one, mul_pow, mul_pow, inv_pow, ← pow_mul]
          have h1 : u ^ (q ^ (n - 1)) * (u ^ ((q + 1) * q ^ (n - 1)))⁻¹ = u⁻¹ := by
            have hexp : (q + 1) * q ^ (n - 1) = q ^ n + q ^ (n - 1) := by
              rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
            rw [hexp, pow_add, pow_card_K_eq_self (F := F) (K := E) u, mul_inv,
              mul_comm u⁻¹ (u ^ (q ^ (n - 1)))⁻¹, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul]
          rw [mul_assoc, h1]
        have hterm1 : u ^ (q ^ 1) * (u ^ (q + 1))⁻¹ = u⁻¹ := by
          rw [pow_one, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul]
        have hinv_eq : u⁻¹ = u ^ (q ^ n - 2) := by
          apply mul_right_cancel₀ hu0
          have hle := Nat.pow_le_pow_right hqpos (show 1 ≤ n by omega); simp only [pow_one] at hle
          rw [inv_mul_cancel₀ hu0, ← pow_succ, show q ^ n - 2 + 1 = q ^ n - 1 by omega, hu_qn1]
        have hsum_Ico : (∑ i ∈ Finset.Ico 1 n, trSum F E 1 (coeffA i * u ^ (baseQVal q n (dig i)))) =
            trSum F E 1 ((a ⟨0, by omega⟩ ^ (q ^ (n - 1)) + a ⟨1, by omega⟩) * u⁻¹) +
            ∑ i ∈ Finset.Ico 2 n, trSum F E 1 (coeffA i * u ^ (q ^ i - q - 1)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
          congr 1
          · simp only [coeffA, show 1 < n by omega, ↓reduceDIte, ↓reduceIte,
              hdig_val 1 le_rfl (by omega), hinv_eq]
          · have hIco_eq : (Finset.Ico 1 n).erase 1 = Finset.Ico 2 n := by
              ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
            rw [hIco_eq]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_Ico] at hi
            rw [hdig_val i (by omega) hi.2, ite_eq_right (show i ≠ 1 by omega)]
        rw [hsum_Ico, add_mul, map_add, ← hterm0, add_assoc]
        congr 1
        -- Match `(Finset.univ : Finset (Fin n)).erase ⟨0, _⟩` with `i = 1` + `Finset.Ico 2 n`!
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
        congr 1
        · rw [mul_assoc, hterm1]
        · refine Finset.sum_bij (fun (k : Fin n) _ => k.1) ?_ ?_ ?_ ?_
          · intro k hk
            have hk1 : k ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [Finset.mem_Ico]
            refine ⟨?_, k.2⟩
            by_contra hlt
            have : k.1 = 0 ∨ k.1 = 1 := by omega
            rcases this with h | h
            · exact hk0 (Fin.ext h)
            · exact hk1 (Fin.ext h)
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro i hi
            rw [Finset.mem_Ico] at hi
            refine ⟨⟨i, hi.2⟩, Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
              Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ _⟩⟩, rfl⟩
          · intro k hk
            have hk1 : k ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk2 : 2 ≤ k.1 := by
              by_contra hlt
              have : k.1 = 0 ∨ k.1 = 1 := by omega
              rcases this with h | h
              · exact hk0 (Fin.ext h)
              · exact hk1 (Fin.ext h)
            congr 1
            rw [mul_assoc]
            have hexp : u ^ (q ^ k.1) * (u ^ (q + 1))⁻¹ = u ^ (q ^ k.1 - q - 1) := by
              have hle : q + 1 ≤ q ^ k.1 := by
                have := Nat.pow_le_pow_right hqpos hk2; nlinarith
              apply mul_right_cancel₀ (pow_ne_zero (q + 1) hu0)
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one, ← pow_add,
                show q ^ k.1 - q - 1 + (q + 1) = q ^ k.1 by omega]
            rw [hexp]
            simp only [coeffA, k.2, ↓reduceDIte, show k.1 ≠ 1 by omega, ↓reduceIte, Fin.eta]
      rw [htr_eq]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [trSum_one_apply, ← Fin.sum_univ_eq_sum_range (fun j => (coeffA i * u ^ (baseQVal q n (dig i))) ^ (q ^ j)) n]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, ← pow_mul, baseQVal_rotDigits hq1 (by omega) (hdig_lt i hi.1 hi.2) (hdig_strict i hi.1 hi.2),
        hpow_mod]
    -- `P` vanishes on all `q^n - 1` nonzero elements of `E`, while `P.natDegree < q^n - 1`, so `P = 0`!
    have hP_zero : P = 0 := by
      by_contra hP_ne
      set Estar : Finset E := (Finset.univ : Finset E).erase 0
      have hsub : Estar ⊆ P.roots.toFinset := by
        intro u hu
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
          hP_eval u (Finset.mem_erase.mp hu).1]
        exact hall u (Finset.mem_erase.mp hu).1
      have hcard_Estar : Estar.card = q ^ n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_K_eq_pow (F := F) (K := E)]
      have hle := le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P))
      omega
    -- Extract every coefficient `coeffA i = 0` for `1 ≤ i < n` using `hexp_inj`!
    have hcoeff_zero : ∀ i ∈ Finset.Ico 1 n, coeffA i = 0 := by
      intro i hi
      have h0 := congrArg (fun R => R.coeff (baseQVal q n (rotDigits (dig i) 0))) hP_zero
      rw [Polynomial.coeff_zero] at h0
      simp only [P, Polynomial.finsetSum_coeff] at h0
      rw [Finset.sum_eq_single i] at h0
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at h0
        · simp only [Polynomial.coeff_C_mul_X_pow, pow_zero, pow_one, ↓reduceIte] at h0
          exact h0
        · intro j _ hj0
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          intro h; exact hj0 (hexp_inj i hi j i hi ⟨0, by omega⟩ h.symm).2
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' hi' hne
        apply Finset.sum_eq_zero
        intro j _
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        intro h; exact hne (hexp_inj i' hi' j i hi ⟨0, by omega⟩ h.symm).1
      · intro h; exact (h hi).elim
    -- Set `c := a 1`; then `a 0 = c^q` and `a i = 0` for `i ≥ 2`!
    refine ⟨a ⟨1, by omega⟩, fun u => ?_⟩
    have ha1_rel : a ⟨0, by omega⟩ ^ (q ^ (n - 1)) + a ⟨1, by omega⟩ = 0 := by
      have h := hcoeff_zero 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      simpa [coeffA, show 1 < n by omega] using h
    have ha0_eq : a ⟨0, by omega⟩ = a ⟨1, by omega⟩ ^ q := by
      have h1 : a ⟨0, by omega⟩ ^ (q ^ (n - 1)) = a ⟨1, by omega⟩ :=
        (add_eq_zero_iff_eq_K F _ _).mp ha1_rel
      have h2 := congrArg (· ^ q) h1
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n),
        pow_card_K_eq_self (F := F) (K := E)] at h2
      exact h2
    have ha_ge2 : ∀ i : Fin n, 2 ≤ i.1 → a i = 0 := by
      intro i hi2
      have h := hcoeff_zero i.1 (Finset.mem_Ico.mpr ⟨by omega, i.2⟩)
      simpa [coeffA, i.2, show i.1 ≠ 1 by omega] using h
    rw [ha_eq u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ (⟨1, by omega⟩ : Fin n)⟩)]
    have hrest0 : (∑ x ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
        a x * u ^ (q ^ x.1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have h0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi2 : 2 ≤ i.1 := by
        by_contra hlt
        have : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases this with h | h
        · exact h0 (Fin.ext h)
        · exact h1 (Fin.ext h)
      rw [ha_ge2 i hi2, zero_mul]
    rw [hrest0, add_zero, ha0_eq, pow_zero, pow_one]; dsimp only; rw [pow_one]
  · -- Direction (←): `ℓ u = c^q * u + c * u^q` ⇒ `trSum 1 (ℓ u * (u^(q+1))⁻¹) = 0`!
    rintro ⟨c, hℓ⟩ u hu0
    rw [hℓ u, add_mul, map_add]
    have h1 : c ^ q * u * (u ^ (q + 1))⁻¹ = (c * u⁻¹) ^ q := by
      rw [mul_pow, inv_pow, mul_assoc]
      congr 1
      apply mul_right_cancel₀ (pow_ne_zero (q + 1) hu0)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one, pow_succ,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), one_mul]
    have h2 : c * u ^ q * (u ^ (q + 1))⁻¹ = c * u⁻¹ := by
      rw [mul_assoc]
      congr 1
      rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), one_mul]
    rw [h1, h2, trSum_one_pow_q, add_self_K F]

/-! ### Theorem 12 (`classification` in arXiv:2612.46533) -/

/-- Theorem 12 (`classification` in arXiv:2612.46533):
Complete classification of all `(A, r)` (`r > 0`) admitting a rank-`r` `F`-linear map `L`
such that `A(x) + L(x^(q+1))` permutes `K`. -/
lemma perm_k1_classification_proof
    (hn2 : 2 ≤ Module.finrank F K)
    (A : K →ₗ[F] K) (r : ℕ) (hr : 0 < r)
    (hex : ∃ L : K →ₗ[F] K,
      Module.finrank F (LinearMap.range L) = r ∧
      Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F + 1)))) :
    (Module.finrank F (LinearMap.ker A) = 0 ∧ r = 1 ∧ Even (Module.finrank F K)) ∨
    (Module.finrank F (LinearMap.ker A) = 0 ∧ r = 2 ∧ 3 ∣ Module.finrank F K) ∨
    (r = 2 ∧ 3 ∣ Module.finrank F K ∧ Odd (Module.finrank F K) ∧
      ∃ lam : K, lam ≠ 0 ∧
        (LinearMap.ker A : Set K) =
          {v : K | ∃ u : K, u + u ^ Fintype.card F + u ^ (Fintype.card F ^ 2) = 0 ∧ v = lam * u}) ∨
    (Odd r ∧ r ∣ Module.finrank F K ∧ Odd (Module.finrank F K) ∧
      ∃ lam : K, lam ≠ 0 ∧
        ((LinearMap.ker A : Set K) = {v : K | ∃ c : F, v = algebraMap F K c * lam} ∨
         (LinearMap.ker A : Set K) = {v : K | ∃ u : K, u ^ (Fintype.card F ^ r) = u ∧ v = lam * u})) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  obtain ⟨L, hLrank, hperm⟩ := hex
  have hperm1 : Function.Bijective (fun x : K => A x + L (x ^ (q ^ 1 + 1))) := by
    simpa only [pow_one] using hperm
  -- Apply Theorem 5 (`perm_criterion_coprime_proof`) and Prop 3 (`finrank_relations_of_perm_proof`).
  have hcop := (perm_criterion_coprime_proof 1 (by decide) (by omega) (Nat.gcd_one_left n) A L).mp hperm1
  have hfin := finrank_relations_of_perm_proof 1 (by decide) (by omega) A L hperm1
  set U : Submodule F K := (LinearMap.range L).comap A
  set V : Submodule F K := orth F K (LinearMap.ker L)
  have hdimU : Module.finrank F U = r := by
    -- `finrank U = finrank (range A ⊓ range L) + finrank (ker A) = finrank (range L) = r`.
    let resA : U →ₗ[F] (LinearMap.range A ⊓ LinearMap.range L : Submodule F K) :=
      { toFun := fun u => ⟨A u.1, ⟨u.1, rfl⟩, u.2⟩
        map_add' := fun a b => Subtype.ext (map_add A a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul A c a.1) }
    have hsurj : Function.Surjective resA := by
      rintro ⟨y, ⟨x, rfl⟩, hyL⟩
      exact ⟨⟨x, hyL⟩, rfl⟩
    have hker_eq : Module.finrank F (LinearMap.ker resA) = Module.finrank F (LinearMap.ker A) := by
      let e : LinearMap.ker resA ≃ₗ[F] LinearMap.ker A :=
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun x => ⟨⟨x.1, by rw [Submodule.mem_comap, LinearMap.mem_ker.mp x.2]; exact Submodule.zero_mem _⟩, Subtype.ext x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker resA
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker_eq, hfin.2.1, hLrank] at hrn
    exact hrn.symm
  have hdimV : Module.finrank F V = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hor := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    rw [hLrank] at hrn
    dsimp only [V] at *; omega
  have hpi_img : (fun u : K => (u ^ (q + 1))⁻¹) '' (U : Set K) = (V : Set K) := by
    have h1 := hcop.1
    simp only [pow_one] at h1
    convert h1 using 1
    · ext v; simp only [Set.mem_image, SetLike.mem_coe, U, Submodule.mem_comap, Set.mem_ofPred_eq]; rfl
    · ext v; simp only [SetLike.mem_coe, V, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.mem_ker, trSum_one_apply]
  have hkerA_le : LinearMap.ker A ≤ U := by
    intro u hu; rw [Submodule.mem_comap, LinearMap.mem_ker.mp hu]; exact Submodule.zero_mem _
  -- Build bilinear form `B : U →ₗ[F] V →ₗ[F] F` with `B u v = Tr(γ_u * v)` where `L γ_u = A u`.
  have hB_well : ∀ u : U, ∃ γ : K, L γ = A u.1 := fun u => u.2
  let γOf : U → K := fun u => Classical.choose (hB_well u)
  have hγOf : ∀ u : U, L (γOf u) = A u.1 := fun u => Classical.choose_spec (hB_well u)
  let B : U →ₗ[F] V →ₗ[F] F :=
    { toFun := fun u =>
        { toFun := fun v => Algebra.trace F K (γOf u * v.1)
          map_add' := fun a b => by simp [mul_add, map_add]
          map_smul' := fun c a => by simp [map_smul] }
      map_add' := fun u₁ u₂ => by
        ext v
        apply FaithfulSMul.algebraMap_injective F K
        change algebraMap F K (Algebra.trace F K (γOf (u₁ + u₂) * v.1)) =
          algebraMap F K (Algebra.trace F K (γOf u₁ * v.1) + Algebra.trace F K (γOf u₂ * v.1))
        rw [map_add, ← trSum_one_eq_algebraMap_trace,
          ← trSum_one_eq_algebraMap_trace, ← trSum_one_eq_algebraMap_trace, ← map_add, ← add_mul]
        exact trSum_gamma_indep v.2 (by rw [hγOf, map_add, hγOf, hγOf, Submodule.coe_add, map_add])
      map_smul' := fun c u => by
        ext v
        apply FaithfulSMul.algebraMap_injective F K
        change algebraMap F K (Algebra.trace F K (γOf (c • u) * v.1)) =
          algebraMap F K (c * Algebra.trace F K (γOf u * v.1))
        rw [RingHom.map_mul, ← Algebra.smul_def,
          ← trSum_one_eq_algebraMap_trace, ← trSum_one_eq_algebraMap_trace, ← map_smul, ← smul_mul_assoc]
        exact trSum_gamma_indep v.2 (by rw [hγOf, map_smul, hγOf, SetLike.val_smul, map_smul]) }
  have hB_rad : ∀ u : U, (∀ v : V, B u v = 0) ↔ u.1 ∈ LinearMap.ker A := by
    intro u
    constructor
    · intro hall
      have hγ_orth : γOf u ∈ orth F K V := by
        intro v hv
        rw [mul_comm, trSum_one_eq_algebraMap_trace]
        have h0 : B u ⟨v, hv⟩ = 0 := hall ⟨v, hv⟩
        change Algebra.trace F K (γOf u * v) = 0 at h0
        rw [h0, map_zero]
      rw [show orth F K V = LinearMap.ker L from orth_orth (LinearMap.ker L)] at hγ_orth
      rw [LinearMap.mem_ker, ← hγOf u]
      exact hγ_orth
    · intro huA v
      have hγ_ker : γOf u ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker, hγOf u, LinearMap.mem_ker.mp huA]
      apply FaithfulSMul.algebraMap_injective F K
      rw [map_zero]
      change algebraMap F K (Algebra.trace F K (γOf u * v.1)) = 0
      rw [← trSum_one_eq_algebraMap_trace]
      exact v.2 (γOf u) hγ_ker
  have hB_diag : ∀ (u : U), u.1 ≠ 0 →
      (Even n → B u ⟨(u.1 ^ (q + 1))⁻¹, by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨u.1, u.2, rfl⟩⟩ ≠ 0) ∧
      (Odd n → B u ⟨(u.1 ^ (q + 1))⁻¹, by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨u.1, u.2, rfl⟩⟩ = 0) := by
    intro u hu0
    have hcond := hcop.2 u.1 hu0 u.2 (γOf u) (hγOf u)
    simp only [pow_one] at hcond
    have halg : algebraMap F K (B u ⟨(u.1 ^ (q + 1))⁻¹, by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨u.1, u.2, rfl⟩⟩) =
        ∑ i ∈ Finset.range n, (γOf u * (u.1 ^ (q + 1))⁻¹) ^ (q ^ i) := by
      change algebraMap F K (Algebra.trace F K (γOf u * (u.1 ^ (q + 1))⁻¹)) = _
      rw [← trSum_one_eq_algebraMap_trace, trSum_one_apply]
    constructor
    · intro hev h0
      rw [h0, map_zero] at halg
      exact hcond.1 hev halg.symm
    · intro hodd
      apply FaithfulSMul.algebraMap_injective F K
      rw [map_zero, halg]
      exact hcond.2 hodd
  have hodd_of_sing : 0 < Module.finrank F (LinearMap.ker A) → Odd n := by
    intro hsing
    rcases Nat.even_or_odd n with hev | hodd
    · exfalso
      have hev_div : Even (n / Nat.gcd 1 n) := by simpa [Nat.gcd_one_left] using hev
      exact not_perm_of_even_quot_and_singular_proof 1 (by decide) (by omega) A L hev_div hsing hperm1
    · exact hodd
  -- Apply Theorem 11 (`pi_image_subspace_iff_proof U`)!
  have hU_class := (pi_image_subspace_iff_proof U).mp ⟨V, hdimV.trans hdimU.symm, hpi_img⟩
  -- Split by `r = 1`, `r = 2`, `r ≥ 3`!
  by_cases hr1 : r = 1
  · -- Case `r = 1`: `U = lam * F`
    have hU_ne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdimU; omega
    obtain ⟨lam, hlamU, hlam0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    have hU_eq : U = Submodule.span F ({lam} : Set K) := by
      symm; apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hlamU
      · rw [finrank_span_singleton hlam0, hdimU, hr1]
    by_cases hnull0 : Module.finrank F (LinearMap.ker A) = 0
    · left
      refine ⟨hnull0, hr1, ?_⟩
      -- Since `ker A = ⊥`, `lam ∉ ker A`, so `∃ v ∈ V, B lam v ≠ 0`; since `V = F ∙ lam^(-(q+1))`, `B lam (lam^(-(q+1))) ≠ 0`, forcing `Even n`!
      have hlam_not_ker : lam ∉ LinearMap.ker A := by
        rw [Submodule.finrank_eq_zero.mp hnull0, Submodule.mem_bot]; exact hlam0
      have hB_ne : ¬ ∀ v : V, B ⟨lam, hlamU⟩ v = 0 := fun hall => hlam_not_ker ((hB_rad ⟨lam, hlamU⟩).mp hall)
      push Not at hB_ne
      obtain ⟨v, hv_ne⟩ := hB_ne
      have hlam_piV : (lam ^ (q + 1))⁻¹ ∈ V := by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨lam, hlamU, rfl⟩
      have hV_eq : V = Submodule.span F ({(lam ^ (q + 1))⁻¹} : Set K) := by
        symm; apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hlam_piV
        · rw [finrank_span_singleton (inv_ne_zero (pow_ne_zero _ hlam0)), hdimV, hr1]
      have hv_span : v.1 ∈ Submodule.span F ({(lam ^ (q + 1))⁻¹} : Set K) := by rw [← hV_eq]; exact v.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
      have hv_eq : v = c • (⟨(lam ^ (q + 1))⁻¹, hlam_piV⟩ : V) := Subtype.ext hc.symm
      rw [hv_eq, map_smul, smul_eq_mul] at hv_ne
      have hB_diag_ne : B ⟨lam, hlamU⟩ ⟨(lam ^ (q + 1))⁻¹, hlam_piV⟩ ≠ 0 :=
        right_ne_zero_of_mul hv_ne
      rcases Nat.even_or_odd n with hev | hodd
      · exact hev
      · exact (hB_diag_ne ((hB_diag ⟨lam, hlamU⟩ hlam0).2 hodd)).elim
    · -- `finrank (ker A) > 0`, so `ker A = U = lam * F` and `Odd n`!
      right; right; right
      have hodd : Odd n := hodd_of_sing (Nat.pos_of_ne_zero hnull0)
      have hkerA_eq : LinearMap.ker A = U := by
        apply Submodule.eq_of_le_of_finrank_eq hkerA_le
        have hle := Submodule.finrank_mono hkerA_le
        omega
      refine ⟨by rw [hr1]; exact odd_one, by rw [hr1]; exact one_dvd n, hodd, lam, hlam0, Or.inl ?_⟩
      rw [hkerA_eq, hU_eq]
      ext v; simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Algebra.smul_def, Set.mem_ofPred_eq]; constructor <;> (rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩)
  by_cases hr2 : r = 2
  · -- Case `r = 2`: from Theorem 11, `3 ∣ n` and `U = lam * ker T`!
    have hcase2 : 3 ∣ n ∧ ∃ lam : K, lam ≠ 0 ∧
        (U : Set K) = {v : K | ∃ u : K, u + u ^ q + u ^ (q ^ 2) = 0 ∧ v = lam * u} := by
      rcases hU_class with h0 | h2 | ⟨hodd_r, _⟩
      · omega
      · exact h2
      · rw [hdimU, hr2] at hodd_r
        exact (Nat.not_odd_iff_even.mpr even_two hodd_r).elim
    obtain ⟨h3n, lam, hlam0, hU_eq⟩ := hcase2
    by_cases hnull0 : Module.finrank F (LinearMap.ker A) = 0
    · right; left; exact ⟨hnull0, hr2, h3n⟩
    · right; right; left
      have hodd : Odd n := hodd_of_sing (Nat.pos_of_ne_zero hnull0)
      have hne_add1 := condition_odd_rank_ne_null_add_one 1 (by decide) (by omega) hodd
        (Nat.gcd_one_left n) A L hperm1
      have hle : Module.finrank F (LinearMap.ker A) ≤ 2 := by
        have := Submodule.finrank_mono hkerA_le; omega
      have hnull2 : Module.finrank F (LinearMap.ker A) = 2 := by omega
      have hkerA_eq : LinearMap.ker A = U :=
        Submodule.eq_of_le_of_finrank_eq hkerA_le (by omega)
      exact ⟨hr2, h3n, hodd, lam, hlam0, by rw [hkerA_eq]; exact hU_eq⟩
  · -- Case `r ≥ 3`: from Theorem 11, `Odd r`, `r ∣ n`, and `U = lam * F_{q^r}`!
    right; right; right
    have hr3 : 3 ≤ r := by omega
    have hcase3 : Odd r ∧ r ∣ n ∧ ∃ lam : K, lam ≠ 0 ∧
        (U : Set K) = {v : K | ∃ u : K, u ^ (q ^ r) = u ∧ v = lam * u} := by
      rcases hU_class with h0 | ⟨h3n, lam, hlam0, hU_kerT⟩ | h3
      · omega
      · exfalso
        have hkerT_eq : (kerT F K).map (LinearMap.mulLeft F lam) = U := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_kerT]
          simp only [LinearMap.mulLeft_apply, mem_kerT, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hdim2 : Module.finrank F U = 2 := by
          rw [← hkerT_eq,
            (Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
              (mul_right_injective₀ hlam0) (kerT F K)).finrank_eq.symm,
            finrank_kerT h3n]
        omega
      · simpa only [hdimU] using h3
    obtain ⟨hr_odd, hrn, lam, hlam0, hU_eq⟩ := hcase3
    -- Transport `B` to the subfield `E := subIntField F K r`!
    let E := subIntField F K r
    have hdimE : Module.finrank F E = r := finrank_subIntField (by omega) hrn
    have hlam_memU : ∀ u : E, lam * u.1 ∈ U := fun u => by
      rw [← SetLike.mem_coe, hU_eq]; exact ⟨u.1, u.2, rfl⟩
    have hlam_memV : ∀ v : E, (lam ^ (q + 1))⁻¹ * v.1 ∈ V := by
      intro v
      have hbijr := pow_e_bijOn_subF (F := F) (K := K) (k := 1) (r := r)
        (by decide) (by omega) (by simp [hr_odd])
      have hvinv : v.1⁻¹ ∈ (subF F K r : Set K) := subF_inv_mem v.2
      obtain ⟨w, hw, hvw⟩ := hbijr.surjOn hvinv
      simp only [pow_one] at hvw
      rw [← SetLike.mem_coe, ← hpi_img]
      refine ⟨lam * w, ?_, ?_⟩
      · rw [SetLike.mem_coe, ← SetLike.mem_coe, hU_eq]; exact ⟨w, hw, rfl⟩
      · dsimp only; rw [mul_pow, mul_inv, hvw, inv_inv]
    let B_E : E →ₗ[F] Module.Dual F E :=
      { toFun := fun u =>
          { toFun := fun v => B ⟨lam * u.1, hlam_memU u⟩ ⟨(lam ^ (q + 1))⁻¹ * v.1, hlam_memV v⟩
            map_add' := fun v₁ v₂ => by
              have hsub : (⟨(lam ^ (q + 1))⁻¹ * (v₁ + v₂).1, hlam_memV (v₁ + v₂)⟩ : V) =
                  ⟨(lam ^ (q + 1))⁻¹ * v₁.1, hlam_memV v₁⟩ + ⟨(lam ^ (q + 1))⁻¹ * v₂.1, hlam_memV v₂⟩ :=
                Subtype.ext (mul_add _ v₁.1 v₂.1)
              rw [hsub, map_add]
            map_smul' := fun c v => by
              have hsub : (⟨(lam ^ (q + 1))⁻¹ * (c • v).1, hlam_memV (c • v)⟩ : V) =
                  c • ⟨(lam ^ (q + 1))⁻¹ * v.1, hlam_memV v⟩ :=
                Subtype.ext (mul_smul_comm c _ v.1)
              rw [hsub, map_smul]; rfl }
        map_add' := fun u₁ u₂ => by
          ext v
          have hsub : (⟨lam * (u₁ + u₂).1, hlam_memU (u₁ + u₂)⟩ : U) =
              ⟨lam * u₁.1, hlam_memU u₁⟩ + ⟨lam * u₂.1, hlam_memU u₂⟩ :=
            Subtype.ext (mul_add lam u₁.1 u₂.1)
          change B ⟨lam * (u₁ + u₂).1, _⟩ _ = B ⟨lam * u₁.1, _⟩ _ + B ⟨lam * u₂.1, _⟩ _
          rw [hsub, map_add]; rfl
        map_smul' := fun c u => by
          ext v
          have hsub : (⟨lam * (c • u).1, hlam_memU (c • u)⟩ : U) =
              c • ⟨lam * u.1, hlam_memU u⟩ :=
            Subtype.ext (mul_smul_comm c lam u.1)
          change B ⟨lam * (c • u).1, _⟩ _ = c • B ⟨lam * u.1, _⟩ _
          rw [hsub, map_smul]; rfl }
    -- Represent `B_E u v = Algebra.trace F E (ℓ u * v)` via `traceToDualLin_bijective` on `E`!
    let eTr : E ≃ₗ[F] Module.Dual F E := LinearEquiv.ofBijective (traceToDualLin F E)
      (traceToDualLin_bijective (F := F) (K := E))
    let ℓ : E →ₗ[F] E := eTr.symm.toLinearMap.comp B_E
    have hℓ_eq : ∀ u v : E, B_E u v = Algebra.trace F E (ℓ u * v) := by
      intro u v
      have h1 : traceToDualLin F E (ℓ u) = B_E u := eTr.apply_symm_apply (B_E u)
      have h2 := congrArg (fun f => f v) h1
      rw [← h2]; change Algebra.trace F E (v * ℓ u) = Algebra.trace F E (ℓ u * v); rw [mul_comm]
    have hdiag_E : ∀ u : E, u ≠ 0 →
        trSum F E 1 (ℓ u * (u ^ (q + 1))⁻¹) =
          algebraMap F E (B ⟨lam * u.1, hlam_memU u⟩
            ⟨((lam * u.1) ^ (q + 1))⁻¹, by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨lam * u.1, hlam_memU u, rfl⟩⟩) := by
      intro u _
      rw [trSum_one_eq_algebraMap_trace, ← hℓ_eq u (u ^ (q + 1))⁻¹]
      congr 1
      change B ⟨lam * u.1, hlam_memU u⟩ ⟨(lam ^ (q + 1))⁻¹ * ((u ^ (q + 1))⁻¹ : E).1, _⟩ = _
      congr 1
      apply Subtype.ext
      simp only [mul_pow, mul_inv]
      rfl
    -- Step 1: Lemma 12 Part 1 forces `Odd n`!
    obtain ⟨u₀, hu₀0, htr0⟩ := bilinear_vanishing_exists (F := F) (E := E) (by rw [hdimE]; omega) ℓ
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with hev | hodd
      · exfalso
        have hdiag_eq := hdiag_E u₀ hu₀0
        rw [htr0] at hdiag_eq
        have hB0 : B ⟨lam * u₀.1, hlam_memU u₀⟩
            ⟨((lam * u₀.1) ^ (q + 1))⁻¹, by rw [← SetLike.mem_coe, ← hpi_img]; exact ⟨lam * u₀.1, hlam_memU u₀, rfl⟩⟩ = 0 :=
          FaithfulSMul.algebraMap_injective F E (hdiag_eq.symm.trans (map_zero _).symm)
        have hlamu0 : lam * u₀.1 ≠ 0 := mul_ne_zero hlam0 (fun h => hu₀0 (Subtype.ext h))
        exact (hB_diag ⟨lam * u₀.1, hlam_memU u₀⟩ hlamu0).1 hev hB0
      · exact hodd
    -- Step 2: Since `Odd n`, `trSum 1 (ℓ u * (u^(q+1))⁻¹) = 0` for all `u ∈ E^*`, and `r ≠ 4` (since `Odd r`)!
    have hall_E : ∀ u : E, u ≠ 0 → trSum F E 1 (ℓ u * (u ^ (q + 1))⁻¹) = 0 := by
      intro u hu0
      rw [hdiag_E u hu0]
      have hlamu0 : lam * u.1 ≠ 0 := mul_ne_zero hlam0 (fun h => hu0 (Subtype.ext h))
      rw [(hB_diag ⟨lam * u.1, hlam_memU u⟩ hlamu0).2 hodd, map_zero]
    have hr_ne4 : Module.finrank F E ≠ 4 := by
      rw [hdimE]; rintro rfl; exact Nat.not_odd_iff_even.mpr (by decide : Even 4) hr_odd
    obtain ⟨c, hℓc⟩ := (bilinear_vanishing_all_iff (F := F) (E := E) (by rw [hdimE]; omega)
      (Or.inr hr_ne4) ℓ).mp hall_E
    -- Characterize `ker A`: `u ∈ E` has `lam * u ∈ ker A ↔ ℓ u = 0 ↔ c^q * u + c * u^q = 0`!
    have hkerA_iff : ∀ u : E, lam * u.1 ∈ LinearMap.ker A ↔ ℓ u = 0 := by
      intro u
      rw [← hB_rad ⟨lam * u.1, hlam_memU u⟩]
      constructor
      · intro hall
        apply eTr.injective
        rw [map_zero]
        ext v
        change eTr (ℓ u) v = 0
        rw [show ℓ u = eTr.symm (B_E u) from rfl, eTr.apply_symm_apply]
        exact hall ⟨(lam ^ (q + 1))⁻¹ * v.1, hlam_memV v⟩
      · intro hℓ0 v
        -- Every `v ∈ V` is `(lam^(q+1))⁻¹ * w` for some `w ∈ E`!
        have hv_img : v.1 ∈ (fun u : K => (u ^ (q + 1))⁻¹) '' (U : Set K) := by
          rw [hpi_img]; exact v.2
        rcases hv_img with ⟨x, hxU, hxv⟩
        rw [hU_eq] at hxU
        rcases hxU with ⟨w, hw, rfl⟩
        have hwE : (w ^ (q + 1))⁻¹ ∈ E := subF_inv_mem (subF_pow_mem hw _)
        have hv_eq : v = ⟨(lam ^ (q + 1))⁻¹ * (w ^ (q + 1))⁻¹, hlam_memV ⟨(w ^ (q + 1))⁻¹, hwE⟩⟩ := by
          apply Subtype.ext; rw [← hxv]; dsimp only; rw [mul_pow, mul_inv]
        rw [hv_eq]
        change B_E u ⟨(w ^ (q + 1))⁻¹, hwE⟩ = 0
        rw [hℓ_eq, hℓ0, zero_mul, map_zero]
    by_cases hc0 : c = 0
    · -- `c = 0` ⇒ `ℓ = 0` ⇒ `ker A = U = lam * subF F K r`!
      refine ⟨hr_odd, hrn, hodd, lam, hlam0, Or.inr ?_⟩
      rw [← hU_eq]
      have hkerA_eq : LinearMap.ker A = U := by
        apply le_antisymm hkerA_le
        intro x hxU
        have hx' : x ∈ (U : Set K) := hxU
        rw [hU_eq] at hx'
        rcases hx' with ⟨u, hu, rfl⟩
        exact (hkerA_iff ⟨u, hu⟩).mpr (by rw [hℓc, hc0]; simp [zero_pow (card_F_pos (F := F)).ne'])
      rw [hkerA_eq]
    · -- `c ≠ 0` ⇒ `ker A = (lam * c) * F`!
      have hc1_ne0 : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
      refine ⟨hr_odd, hrn, hodd, lam * c.1, mul_ne_zero hlam0 hc1_ne0, Or.inl ?_⟩
      ext v
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
      constructor
      · intro hvA
        have hvU : v ∈ (U : Set K) := hkerA_le hvA
        rw [hU_eq] at hvU
        rcases hvU with ⟨u, hu, rfl⟩
        have hℓ0 : c ^ q * ⟨u, hu⟩ + c * (⟨u, hu⟩ : E) ^ q = 0 := by
          rw [← hℓc ⟨u, hu⟩]; exact (hkerA_iff ⟨u, hu⟩).mp hvA
        have hdiv_q : (⟨u, hu⟩ * c⁻¹ : E) ^ q = ⟨u, hu⟩ * c⁻¹ := by
          rw [mul_pow, inv_pow]
          apply mul_left_cancel₀ (pow_ne_zero q hc0)
          apply mul_right_cancel₀ hc0
          have h1 : c ^ q * (⟨u, hu⟩ : E) = c * (⟨u, hu⟩ : E) ^ q :=
            (add_eq_zero_iff_eq_K F _ _).mp hℓ0
          calc c ^ q * ((⟨u, hu⟩ : E) ^ q * (c ^ q)⁻¹) * c
              = c * (⟨u, hu⟩ : E) ^ q := by
                  rw [mul_comm ((⟨u, hu⟩ : E) ^ q), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero q hc0),
                    one_mul, mul_comm]
            _ = c ^ q * (⟨u, hu⟩ : E) := h1.symm
            _ = c ^ q * ((⟨u, hu⟩ : E) * c⁻¹) * c := by
                  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
        obtain ⟨a, ha⟩ := (mem_subF_one_iff (F := F) (K := E) (⟨u, hu⟩ * c⁻¹ : E)).mp
          (by rw [mem_subF, pow_one]; exact hdiv_q)
        refine ⟨a, ?_⟩
        have hu_eq : (⟨u, hu⟩ : E) = algebraMap F E a * c := by
          rw [ha, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
        have hu_val : u = algebraMap F K a * c.1 := congrArg Subtype.val hu_eq
        rw [hu_val]; ring
      · rintro ⟨a, rfl⟩
        have hu_mem : algebraMap F K a * c.1 ∈ E :=
          E.mul_mem (E.algebraMap_mem a) c.2
        have hval : lam * (algebraMap F K a * c.1) = algebraMap F K a * (lam * c.1) := by ring
        rw [← hval]
        apply (hkerA_iff ⟨algebraMap F K a * c.1, hu_mem⟩).mpr
        rw [hℓc]
        have heq : (⟨algebraMap F K a * c.1, hu_mem⟩ : E) = algebraMap F E a * c := Subtype.ext rfl
        have haq : (algebraMap F E a) ^ q = algebraMap F E a := by
          simpa only [pow_one] using pow_q_algebraMap (F := F) (K := E) 1 a
        rw [heq, mul_pow, haq]
        calc c ^ q * (algebraMap F E a * c) + c * (algebraMap F E a * c ^ q)
            = algebraMap F E a * (c ^ q * c) + algebraMap F E a * (c ^ q * c) := by ring
          _ = 0 := add_self_K F _

/-! ### Theorem 13 (Final Theorem of Section 5 in arXiv:2612.46533) -/

/-- Theorem 13 (final theorem of Section 5 in arXiv:2612.46533):
Complete explicit classification for `A(x) = x + x^q` and `k = 1`: `x + x^q + L(x^(q+1))`
permutes `K` iff `n` is odd and `L(x) = α Tr_r(x) + (α + β) Tr(x)` for some positive odd
divisor `r ∣ n`, `α ∈ F^*`, and `β ∈ K` with `Tr(β) ≠ 0`. -/
lemma perm_k1_artin_schreier_iff_proof
    (hn2 : 2 ≤ Module.finrank F K)
    (L : K →ₗ[F] K) :
    Function.Bijective (fun x : K => x + x ^ Fintype.card F + L (x ^ (Fintype.card F + 1))) ↔
      Odd (Module.finrank F K) ∧
      ∃ r : ℕ, Odd r ∧ r ∣ Module.finrank F K ∧
        ∃ α : F, α ≠ 0 ∧
          ∃ β : K,
            (∑ i ∈ Finset.range (Module.finrank F K), β ^ (Fintype.card F ^ i)) ≠ 0 ∧
            ∀ x : K, L x =
              algebraMap F K α *
                (∑ i ∈ Finset.range (Module.finrank F K / r), x ^ (Fintype.card F ^ (r * i))) +
              (algebraMap F K α + β) *
                (∑ i ∈ Finset.range (Module.finrank F K), x ^ (Fintype.card F ^ i)) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  constructor
  · intro hperm
    set A : K →ₗ[F] K := artinMap F K 1
    have hA_apply : ∀ x : K, A x = x + x ^ q := fun x => by simp only [A, artinMap, LinearMap.coe_mk, AddHom.coe_mk, pow_one]; rfl
    have hkerA : LinearMap.ker A = subF F K 1 := by
      rw [ker_artinMap (F := F) (K := K) 1, Nat.gcd_one_left]
    have hnullA : Module.finrank F (LinearMap.ker A) = 1 := by
      rw [hkerA, finrank_subF_of_dvd (by decide) (one_dvd n)]
    have hpermA : Function.Bijective (fun x : K => A x + L (x ^ (q + 1))) := by
      simpa only [hA_apply] using hperm
    have hperm1 : Function.Bijective (fun x : K => A x + L (x ^ (q ^ 1 + 1))) := by
      simpa only [pow_one] using hpermA
    set r := Module.finrank F (LinearMap.range L)
    have hfin := finrank_relations_of_perm_proof 1 (by decide) (by omega) A L hperm1
    have hr_pos : 0 < r := by
      have : Module.finrank F (LinearMap.ker A) ≤ r := by omega
      omega
    -- Apply Theorem 12 (`perm_k1_classification_proof`)!
    have hclass := perm_k1_classification_proof hn2 A r hr_pos ⟨L, rfl, hpermA⟩
    have hcase4 : Odd r ∧ r ∣ n ∧ Odd n := by
      rcases hclass with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h3n, _, lam, hlam0, hker_kerT⟩ | ⟨hodd_r, hrn, hodd_n, _⟩
      · omega
      · omega
      · exfalso
        have hkerT_eq : (kerT F K).map (LinearMap.mulLeft F lam) = LinearMap.ker A := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hker_kerT]
          simp only [LinearMap.mulLeft_apply, mem_kerT, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hdim2 : Module.finrank F (LinearMap.ker A) = 2 := by
          rw [← hkerT_eq,
            (Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
              (mul_right_injective₀ hlam0) (kerT F K)).finrank_eq.symm,
            finrank_kerT h3n]
        omega
      · exact ⟨hodd_r, hrn, hodd_n⟩
    obtain ⟨hr_odd, hrn, hodd_n⟩ := hcase4
    refine ⟨hodd_n, r, hr_odd, hrn, ?_⟩
    -- Determine `U = (range L).comap A` and `V = orth (ker L)` using `1 ∈ ker A ≤ U`!
    have hcop := (perm_criterion_coprime_proof 1 (by decide) (by omega) (Nat.gcd_one_left n) A L).mp hperm1
    set U : Submodule F K := (LinearMap.range L).comap A
    set V : Submodule F K := orth F K (LinearMap.ker L)
    have hdimU : Module.finrank F U = r := by
      let resA : U →ₗ[F] (LinearMap.range A ⊓ LinearMap.range L : Submodule F K) :=
        { toFun := fun u => ⟨A u.1, ⟨u.1, rfl⟩, u.2⟩
          map_add' := fun a b => Subtype.ext (map_add A a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul A c a.1) }
      have hsurj : Function.Surjective resA := by
        rintro ⟨y, ⟨x, rfl⟩, hyL⟩; exact ⟨⟨x, hyL⟩, rfl⟩
      have hker_eq : Module.finrank F (LinearMap.ker resA) = Module.finrank F (LinearMap.ker A) := by
        let e : LinearMap.ker resA ≃ₗ[F] LinearMap.ker A :=
          { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            invFun := fun x => ⟨⟨x.1, by rw [Submodule.mem_comap, LinearMap.mem_ker.mp x.2]; exact Submodule.zero_mem _⟩, Subtype.ext x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      have hrn' := LinearMap.finrank_range_add_finrank_ker resA
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker_eq, hfin.2.1] at hrn'
      exact hrn'.symm
    have hdimV : Module.finrank F V = r := by
      have hrn' := LinearMap.finrank_range_add_finrank_ker L
      have hor := finrank_orth (F := F) (K := K) (LinearMap.ker L)
      dsimp only [V, r] at *; omega
    have hpi_img : (fun u : K => (u ^ (q + 1))⁻¹) '' (U : Set K) = (V : Set K) := by
      have h1 := hcop.1; simp only [pow_one] at h1
      convert h1 using 1
      · ext v; simp only [Set.mem_image, SetLike.mem_coe, U, Submodule.mem_comap, Set.mem_ofPred_eq]; rfl
      · ext v; simp only [SetLike.mem_coe, V, orth, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.mem_ker, trSum_one_apply]
    have h1_memU : (1 : K) ∈ U := by
      rw [Submodule.mem_comap, hA_apply, one_pow, add_self_K F]; exact Submodule.zero_mem _
    have hU_eq_subF : U = subF F K r := by
      have hU_class := (pi_image_subspace_iff_proof U).mp ⟨V, hdimV.trans hdimU.symm, hpi_img⟩
      rcases hU_class with h0 | ⟨h3n, lam, hlam0, hU_kerT⟩ | ⟨_, _, lam, hlam0, hU_sub⟩
      · omega
      · exfalso
        have hkerT_eq : (kerT F K).map (LinearMap.mulLeft F lam) = U := by
          ext v; rw [Submodule.mem_map, ← SetLike.mem_coe, hU_kerT]
          simp only [LinearMap.mulLeft_apply, mem_kerT, Set.mem_ofPred_eq]
          constructor <;> (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩)
        have hdim2 : Module.finrank F U = 2 := by
          rw [← hkerT_eq,
            (Submodule.equivMapOfInjective (LinearMap.mulLeft F lam)
              (mul_right_injective₀ hlam0) (kerT F K)).finrank_eq.symm,
            finrank_kerT h3n]
        have h2 : r = 2 := by omega
        rw [h2] at hr_odd
        exact Nat.not_odd_iff_even.mpr even_two hr_odd
      · rw [hdimU] at hU_sub
        have h1_in : (1 : K) ∈ (U : Set K) := h1_memU
        rw [hU_sub] at h1_in
        rcases h1_in with ⟨u₁, hu₁, h1eq⟩
        have hlam_inv : lam⁻¹ ∈ subF F K r := by
          have : lam⁻¹ = u₁ := by
            apply mul_left_cancel₀ hlam0
            rw [mul_inv_cancel₀ hlam0, h1eq]
          rw [this]; exact hu₁
        have hlam_sub : lam ∈ subF F K r := by
          simpa only [inv_inv] using subF_inv_mem hlam_inv
        apply SetLike.ext'
        rw [hU_sub]
        ext v; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_subF]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact subF_mul_mem hlam_sub hu
        · intro hv; exact ⟨lam⁻¹ * v, subF_mul_mem hlam_inv hv, (mul_inv_cancel_left₀ hlam0 v).symm⟩
    have hV_eq_subF : V = subF F K r := by
      have hbijr := pow_e_bijOn_subF (F := F) (K := K) (k := 1) (r := r)
        (by decide) hr_pos (by simp [hr_odd])
      apply SetLike.ext'; rw [← hpi_img, hU_eq_subF]
      ext z; simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact subF_inv_mem (subF_pow_mem hu _)
      · intro hz
        obtain ⟨u, hu, hzu⟩ := hbijr.surjOn (subF_inv_mem hz)
        simp only [pow_one] at hzu
        exact ⟨u, hu, by rw [hzu, inv_inv]⟩
    have hkerL : LinearMap.ker L = LinearMap.ker (trSum F K r) := by
      rw [← orth_orth (LinearMap.ker L), show orth F K (LinearMap.ker L) = V from rfl,
        hV_eq_subF, orth_subF hr_pos hrn]
    have hodd_nr : Odd (n / r) := by
      obtain ⟨t, ht⟩ := hrn
      have hdiv : n / r = t := by rw [ht, Nat.mul_div_cancel_left t hr_pos]
      rw [hdiv]
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | hodd_t
      · exfalso
        have hev_n : Even n := ⟨r * m, by rw [ht, hm]; ring⟩
        exact Nat.not_odd_iff_even.mpr hev_n hodd_n
      · exact hodd_t
    -- For every `x : K`, `L x = L (trSum F K r x)`.
    have hL_tr : ∀ x : K, L x = L (trSum F K r x) := by
      intro x
      have hdiff : x + trSum F K r x ∈ LinearMap.ker L := by
        rw [hkerL, LinearMap.mem_ker, map_add, trSum_of_mem_subF (trSum_mem_subF hr_pos hrn x),
          ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hodd_nr h).elim), add_self_K F]
      have h0 : L x + L (trSum F K r x) = 0 := by
        rw [← map_add]; exact LinearMap.mem_ker.mp hdiff
      exact (add_eq_zero_iff_eq_K F _ _).mp h0
    -- Helper: once we have `α ≠ 0` and `β` with `∀ x, L x = α * trSum r x + (α + β) * trSum 1 x`,
    -- `perm_trace_construction_iff_proof` immediately yields `trSum 1 β ≠ 0`!
    have hfinish : ∀ (α : F), α ≠ 0 → ∀ (β : K),
        (∀ x : K, L x = algebraMap F K α * trSum F K r x + (algebraMap F K α + β) * trSum F K 1 x) →
        ∃ α' : F, α' ≠ 0 ∧ ∃ β' : K,
          (∑ i ∈ Finset.range n, β' ^ (q ^ i)) ≠ 0 ∧
          ∀ x : K, L x =
            algebraMap F K α' * (∑ i ∈ Finset.range (n / r), x ^ (q ^ (r * i))) +
            (algebraMap F K α' + β') * (∑ i ∈ Finset.range n, x ^ (q ^ i)) := by
      intro α hα0 β hL_form
      refine ⟨α, hα0, β, ?_, fun x => by simpa [trSum_apply, trSum_one_apply] using hL_form x⟩
      have htr_iff := perm_trace_construction_iff_proof (F := F) (K := K) 1 r (by decide) (by omega)
        (by simpa [Nat.gcd_one_left] using hodd_n) (by simp) hrn
        (algebraMap F K α) β
        (fun h => hα0 (FaithfulSMul.algebraMap_injective F K (h.trans (map_zero _).symm)))
        (by simpa [Nat.gcd_one_left] using pow_q_algebraMap (F := F) (K := K) 1 α)
      simp only [Nat.gcd_one_left, pow_one, Nat.div_one, one_mul] at htr_iff
      apply htr_iff.mp
      convert hperm using 1
      funext x
      rw [hL_form (x ^ (q + 1)), trSum_apply, trSum_one_apply]
      ring
    -- Split `r = 1` vs `r ≥ 3`!
    by_cases hr1 : r = 1
    · -- `r = 1`: `L x = L (trSum 1 x) = trSum 1 x * L 1`, take `α = 1`, `β = L 1`!
      apply hfinish 1 one_ne_zero (L 1)
      intro x
      rw [hL_tr x, hr1]
      have htr1_mem : trSum F K 1 x ∈ subF F K 1 := trSum_mem_subF (by decide) (one_dvd n) x
      obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp htr1_mem
      have hL_c : L (trSum F K 1 x) = trSum F K 1 x * L 1 := by
        rw [← hc]
        conv_lhs => rw [show algebraMap F K c = c • (1 : K) by rw [Algebra.smul_def, mul_one], map_smul]
        rw [Algebra.smul_def]
      rw [hL_c, RingHom.map_one (algebraMap F K), one_mul, add_mul, one_mul, ← add_assoc,
        add_self_K F, zero_add, mul_comm]
    · -- `r ≥ 3`: apply Lemma 12 Part 2 on `E := subIntField F K r`!
      have hr3 : 3 ≤ r := by rcases hr_odd with ⟨m, hm⟩; omega
      let E := subIntField F K r
      have hdimE : Module.finrank F E = r := finrank_subIntField hr_pos hrn
      -- `L` restricted to `E` is an `F`-linear isomorphism `ell : E ≃ₗ[F] range L`!
      let ell_lin : E →ₗ[F] LinearMap.range L :=
        { toFun := fun u => ⟨L u.1, u.1, rfl⟩
          map_add' := fun a b => Subtype.ext (map_add L a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul L c a.1) }
      have hell_inj : Function.Injective ell_lin := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        apply Subtype.ext
        have hu_ker : u.1 ∈ LinearMap.ker L := congrArg Subtype.val hu
        rw [hkerL, LinearMap.mem_ker, trSum_of_mem_subF u.2,
          ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hodd_nr h).elim)] at hu_ker
        exact hu_ker
      have hell_bij : Function.Bijective ell_lin :=
        ⟨hell_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimE).mp hell_inj⟩
      let ell : E ≃ₗ[F] LinearMap.range L := LinearEquiv.ofBijective ell_lin hell_bij
      -- Define `φ : E →ₗ[F] E := ell⁻¹ ∘ (A|_E)` so `L (φ u) = A u` for every `u ∈ E`!
      let A_res : E →ₗ[F] LinearMap.range L :=
        { toFun := fun u => ⟨A u.1, by
            have huU : u.1 ∈ U := by rw [hU_eq_subF]; exact u.2
            exact huU⟩
          map_add' := fun a b => Subtype.ext (map_add A a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul A c a.1) }
      let φ : E →ₗ[F] E := ell.symm.toLinearMap.comp A_res
      have hL_φ : ∀ u : E, L (φ u).1 = A u.1 := fun u =>
        congrArg Subtype.val (ell.apply_symm_apply (A_res u))
      -- Show `∀ u : E, u ≠ 0 → trSum F E 1 (φ u * (u^(q+1))⁻¹) = 0`!
      have hall_φ : ∀ u : E, u ≠ 0 → trSum F E 1 (φ u * (u ^ (q + 1))⁻¹) = 0 := by
        intro u hu0
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, coe_trSum_subIntField hr_pos hrn]
        have hu1_ne0 : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
        have huU : u.1 ∈ U := by rw [hU_eq_subF]; exact u.2
        have hcond := (hcop.2 u.1 hu1_ne0 huU (φ u).1 (hL_φ u)).2 hodd_n
        simp only [pow_one] at hcond
        have htr_K : trSum F K 1 ((φ u).1 * (u.1 ^ (q + 1))⁻¹) = 0 := by
          rw [trSum_one_apply]; exact hcond
        have hprod_mem : (φ u).1 * (u.1 ^ (q + 1))⁻¹ ∈ subF F K r :=
          subF_mul_mem (φ u).2 (subF_inv_mem (subF_pow_mem u.2 _))
        have hrel : relTr F K r 1 ((φ u).1 * (u.1 ^ (q + 1))⁻¹) =
            trSum F K 1 ((φ u).1 * (u.1 ^ (q + 1))⁻¹) := by
          rw [← relTr_trSum (by decide) (one_dvd r) hrn,
            trSum_of_mem_subF hprod_mem,
            ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hodd_nr h).elim)]
        have hcoe_eq : (φ u * (u ^ (q + 1))⁻¹ : E).1 = (φ u).1 * (u.1 ^ (q + 1))⁻¹ := rfl
        rw [hcoe_eq, hrel, htr_K]
      -- Apply Lemma 12 Part 2 on `E` (since `Odd r` ⇒ `r ≠ 4`)!
      have hr_ne4 : Module.finrank F E ≠ 4 := by
        intro h4; rw [hdimE] at h4; rw [h4] at hr_odd
        exact Nat.not_odd_iff_even.mpr (by decide : Even 4) hr_odd
      obtain ⟨c, hφc⟩ := (bilinear_vanishing_all_iff (F := F) (E := E) (by rw [hdimE]; omega)
        (Or.inr hr_ne4) φ).mp hall_φ
      -- Plug in `u = 1`: `φ 1 = 0` ⇒ `c^q = c`, so `c = algebraMap F E c₀` with `c₀ ≠ 0`!
      have hφ1 : φ 1 = 0 := by
        apply ell.injective
        apply Subtype.ext
        change L (φ 1).1 = L (0 : E).1
        rw [hL_φ 1, OneMemClass.coe_one, hA_apply, one_pow, add_self_K F, ZeroMemClass.coe_zero, map_zero]
      have hcq : c ^ q = c := by
        have h := hφc 1
        rw [hφ1, mul_one, one_pow, mul_one] at h
        exact (add_eq_zero_iff_eq_K F _ _).mp h.symm
      obtain ⟨c₀, hc₀⟩ := (mem_subF_one_iff (F := F) (K := E) c).mp (by rw [mem_subF, pow_one]; exact hcq)
      have hc₀_ne0 : c₀ ≠ 0 := by
        intro h0
        have hc_zero : c = 0 := by rw [← hc₀, h0, map_zero]
        have hA_zero : ∀ u : E, A u.1 = 0 := by
          intro u; rw [← hL_φ u, hφc u, hc_zero]; simp [zero_pow (card_F_pos (F := F)).ne']
        have hE_le : subF F K r ≤ LinearMap.ker A := fun u hu => LinearMap.mem_ker.mpr (hA_zero ⟨u, hu⟩)
        have hle := Submodule.finrank_mono hE_le
        rw [finrank_subF_of_dvd hr_pos hrn, hnullA] at hle
        omega
      set α : F := c₀⁻¹
      have hα0 : α ≠ 0 := inv_ne_zero hc₀_ne0
      -- For every `u ∈ E`, `L (u + u^q) = algebraMap F K α * (u + u^q)`!
      have hL_artin : ∀ u : E, L (u.1 + u.1 ^ q) = algebraMap F K α * (u.1 + u.1 ^ q) := by
        intro u
        have hφu : φ u = c₀ • (u + u ^ q) := by
          have hc1 := pow_q_algebraMap (F := F) (K := E) 1 c₀
          simp only [pow_one] at hc1
          rw [hφc u, ← hc₀, hc1, ← mul_add, Algebra.smul_def]
        have h1 : c₀ • L (u.1 + u.1 ^ q) = u.1 + u.1 ^ q := by
          have hval : (φ u).1 = c₀ • (u.1 + u.1 ^ q) := by
            rw [hφu]; rfl
          rw [← map_smul, ← hval, hL_φ u, hA_apply]
        have h2 := congrArg (fun z => α • z) h1
        rw [smul_smul, inv_mul_cancel₀ hc₀_ne0, one_smul] at h2
        rw [← Algebra.smul_def, h2]
      -- Since `range (artinMap F E 1) = ker (trSum F E 1)`, `L z = α * z` for all `z ∈ ker (trSum F E 1)`!
      have hL_kerTr : ∀ z : E, trSum F E 1 z = 0 → L z.1 = algebraMap F K α * z.1 := by
        intro z hz
        have hz_mem : z ∈ LinearMap.range (artinMap F E 1) := by
          rw [range_artinMap (F := F) (K := E) (by decide), Nat.gcd_one_left]
          exact hz
        rcases hz_mem with ⟨u, rfl⟩
        have hval : (artinMap F E 1 u).1 = u.1 + u.1 ^ q := by
          simp only [artinMap, LinearMap.coe_mk, AddHom.coe_mk, pow_one]; rfl
        rw [hval]
        exact hL_artin u
      -- Set `β := L 1` and decompose `w = (w + trSum F E 1 w) + trSum F E 1 w` for `w = trSum F K r x ∈ E`!
      apply hfinish α hα0 (L 1)
      intro x
      rw [hL_tr x]
      let w : E := ⟨trSum F K r x, trSum_mem_subF hr_pos hrn x⟩
      have htrw_mem : trSum F E 1 w ∈ subF F E 1 :=
        trSum_mem_subF (by decide) (one_dvd _) w
      have htrw_idem : trSum F E 1 (trSum F E 1 w) = trSum F E 1 w := by
        rw [trSum_of_mem_subF htrw_mem, hdimE, Nat.div_one,
          ite_eq_right_iff.mpr (fun h => (Nat.not_even_iff_odd.mpr hr_odd h).elim)]
      have hz_ker : trSum F E 1 (w + trSum F E 1 w) = 0 := by
        rw [map_add, htrw_idem, add_self_K F]
      have hLz := hL_kerTr (w + trSum F E 1 w) hz_ker
      have htrw_val : (trSum F E 1 w).1 = trSum F K 1 x := by
        rw [coe_trSum_subIntField hr_pos hrn]
        exact relTr_trSum (by decide) (one_dvd r) hrn x
      obtain ⟨t, ht⟩ := (mem_subF_one_iff (F := F) (K := E) (trSum F E 1 w)).mp htrw_mem
      have ht_val : algebraMap F K t = trSum F K 1 x := by
        rw [← htrw_val, ← ht]; rfl
      have hL_trw : L (trSum F E 1 w).1 = L 1 * trSum F K 1 x := by
        rw [htrw_val, ← ht_val]
        conv_lhs => rw [show algebraMap F K t = t • (1 : K) by rw [Algebra.smul_def, mul_one], map_smul]
        rw [Algebra.smul_def, mul_comm]
      have hLw_add : L w.1 + L (trSum F E 1 w).1 = algebraMap F K α * (w.1 + (trSum F E 1 w).1) := by
        rw [← map_add]; exact hLz
      have hLw : L w.1 = algebraMap F K α * w.1 + (algebraMap F K α + L 1) * trSum F K 1 x := by
        have h0 : L w.1 + (algebraMap F K α * w.1 + (algebraMap F K α + L 1) * trSum F K 1 x) = 0 := by
          rw [add_mul, ← hL_trw, ← htrw_val]
          calc L w.1 + (algebraMap F K α * w.1 + (algebraMap F K α * (trSum F E 1 w).1 + L (trSum F E 1 w).1))
              = (L w.1 + L (trSum F E 1 w).1) + algebraMap F K α * (w.1 + (trSum F E 1 w).1) := by ring
            _ = 0 := by rw [hLw_add, add_self_K F]
        exact (add_eq_zero_iff_eq_K F _ _).mp h0
      exact hLw
  · -- Direction (←): direct from Theorem 10 (`perm_trace_construction_iff_proof`)!
    rintro ⟨hodd_n, r, hr_odd, hrn, α, hα0, β, htrβ_ne, hL_form⟩
    have htr_iff := perm_trace_construction_iff_proof (F := F) (K := K) 1 r (by decide) (by omega)
      (by simpa [Nat.gcd_one_left] using hodd_n) (by simp) hrn
      (algebraMap F K α) β
      (fun h => hα0 (FaithfulSMul.algebraMap_injective F K (h.trans (map_zero _).symm)))
      (by simpa [Nat.gcd_one_left] using pow_q_algebraMap (F := F) (K := K) 1 α)
    simp only [Nat.gcd_one_left, pow_one, Nat.div_one, one_mul] at htr_iff
    have hbij := htr_iff.mpr htrβ_ne
    convert hbij using 1
    funext x
    rw [hL_form (x ^ (q + 1))]
    ring

end CompleteClassification

end EvenCharPermPoly
