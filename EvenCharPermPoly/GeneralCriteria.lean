module

public import EvenCharPermPoly.FiniteFieldBasics
public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

namespace EvenCharPermPoly

section GeneralCriteria

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]

/-- Theorem 1 (`condition1` in arXiv:2612.46533). -/
lemma perm_criterion_kernel_trace_proof
    (k : ℕ) (hk0 : 0 < k) (_hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L →
        ¬ ∃ w : K,
          (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
            w ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i))) = 0 ∧
          A u + L (u ^ (Fintype.card F ^ k + 1)) = L (u ^ (Fintype.card F ^ k + 1) * w) := by
  set q := Fintype.card F
  set e := q ^ k + 1
  set d := Nat.gcd k (Module.finrank F K)
  set f : K → K := fun x => A x + L (x ^ e)
  have hdiff : ∀ (u v : K),
      f (u + u * v) + f (u * v) = A u + L (u ^ e) + L (u ^ e * (v + v ^ (q ^ k))) := by
    intro u v
    have hpow : (u + u * v) ^ e + (u * v) ^ e = u ^ e + u ^ e * (v + v ^ (q ^ k)) := by
      have h1 : (u + u * v) ^ (q ^ k) = u ^ (q ^ k) + u ^ (q ^ k) * v ^ (q ^ k) := by
        rw [pow_q_add (F := F), mul_pow]
      calc (u + u * v) ^ e + (u * v) ^ e
          = (u + u * v) ^ (q ^ k) * (u + u * v) + (u * v) ^ (q ^ k) * (u * v) := by
              simp only [e, pow_succ]
        _ = (u ^ (q ^ k) + u ^ (q ^ k) * v ^ (q ^ k)) * (u + u * v) +
              (u ^ (q ^ k) * v ^ (q ^ k)) * (u * v) := by rw [h1, mul_pow]
        _ = u ^ (q ^ k) * u + u ^ (q ^ k) * u * (v + v ^ (q ^ k)) +
              (u ^ (q ^ k) * v ^ (q ^ k) * (u * v) + u ^ (q ^ k) * v ^ (q ^ k) * (u * v)) := by
              ring
        _ = u ^ e + u ^ e * (v + v ^ (q ^ k)) := by
              rw [add_self_K F, add_zero]; simp only [e, pow_succ]
    calc f (u + u * v) + f (u * v)
        = (A (u + u * v) + A (u * v)) + (L ((u + u * v) ^ e) + L ((u * v) ^ e)) := by
            simp only [f]; ring
      _ = A ((u + u * v) + u * v) + L ((u + u * v) ^ e + (u * v) ^ e) := by
            rw [← map_add, ← map_add]
      _ = A u + L (u ^ e + u ^ e * (v + v ^ (q ^ k))) := by
            rw [add_assoc, add_self_K F, add_zero, hpow]
      _ = A u + L (u ^ e) + L (u ^ e * (v + v ^ (q ^ k))) := by
            rw [map_add, add_assoc]
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro hinj u hu _ ⟨w, hw0, hw_eq⟩
    have hw_ker : w ∈ LinearMap.ker (trSum F K d) := hw0
    rw [← range_artinMap (F := F) hk0] at hw_ker
    rcases hw_ker with ⟨v, hv⟩
    change v + v ^ (q ^ k) = w at hv
    have hfeq : f (u + u * v) = f (u * v) := by
      rw [← add_eq_zero_iff_eq_K F, hdiff u v, hv, ← hw_eq, add_self_K F]
    have hxy := hinj hfeq
    have hu0 : u = 0 := by
      have := congrArg (· + u * v) hxy
      simpa only [add_assoc, add_self_K F, add_zero] using this
    exact hu hu0
  · intro hall x y hxy
    by_contra hne
    set u := x + y
    have hu0 : u ≠ 0 := by
      intro h0; exact hne ((add_eq_zero_iff_eq_K F x y).mp h0)
    set v := u⁻¹ * y
    have huv : u * v = y := mul_inv_cancel_left₀ hu0 y
    have huuv : u + u * v = x := by
      rw [huv]; simp only [u, add_assoc, add_self_K F, add_zero]
    have hsum0 : f (u + u * v) + f (u * v) = 0 := by
      rw [huuv, huv, hxy, add_self_K F]
    rw [hdiff u v, add_eq_zero_iff_eq_K F] at hsum0
    have hw_mem : v + v ^ (q ^ k) ∈ LinearMap.ker (trSum F K d) := by
      rw [← range_artinMap (F := F) hk0]
      exact ⟨v, rfl⟩
    have hAu_mem : A u ∈ LinearMap.range L := by
      refine ⟨u ^ e * (v + v ^ (q ^ k)) + u ^ e, ?_⟩
      rw [map_add, ← hsum0, add_assoc, add_self_K F, add_zero]
    exact hall u hu0 hAu_mem ⟨v + v ^ (q ^ k), hw_mem, hsum0⟩

/-- Corollary 2 (`necessity` in arXiv:2612.46533). -/
lemma not_perm_of_even_quot_and_singular_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K)
    (heven : Even (Module.finrank F K / Nat.gcd k (Module.finrank F K)))
    (hsing : 0 < Module.finrank F (LinearMap.ker A)) :
    ¬ Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) := by
  intro hbij
  have hcrit := (perm_criterion_kernel_trace_proof k hk0 hkn A L).mp hbij
  have hne : LinearMap.ker A ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hsing; omega
  obtain ⟨u, hu_ker, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hAu0 : A u = 0 := hu_ker
  have htr1 : trSum F K (Nat.gcd k (Module.finrank F K)) 1 = 0 := by
    rw [trSum_of_mem_subF (subF_one_mem _)]
    exact ite_eq_left_iff.mpr (fun h => (h heven).elim)
  apply hcrit u hu0 (by rw [hAu0]; exact Submodule.zero_mem _)
  refine ⟨1, htr1, ?_⟩
  rw [hAu0, zero_add, mul_one]

omit [CharP F 2] in
/-- Proposition 3 (`dimension` in arXiv:2612.46533). -/
lemma finrank_relations_of_perm_proof
    (k : ℕ) (_hk0 : 0 < k) (_hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hperm : Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1)))) :
    LinearMap.range A ⊔ LinearMap.range L = ⊤ ∧
    Module.finrank F (LinearMap.range A ⊓ LinearMap.range L : Submodule F K) +
        Module.finrank F (LinearMap.ker A) =
      Module.finrank F (LinearMap.range L) ∧
    Module.finrank F ((LinearMap.range L).comap A) =
      Module.finrank F (LinearMap.range L) := by
  have hsup : LinearMap.range A ⊔ LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hperm.2 y
    rw [← hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x ^ (Fintype.card F ^ k + 1), rfl⟩
  have hinf : Module.finrank F (LinearMap.range A ⊓ LinearMap.range L : Submodule F K) +
      Module.finrank F (LinearMap.ker A) = Module.finrank F (LinearMap.range L) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range L)
    rw [hsup, finrank_top] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    omega
  have hW : Module.finrank F ((LinearMap.range L).comap A) = Module.finrank F (LinearMap.range L) := by
    set W := (LinearMap.range L).comap A
    let AW : W →ₗ[F] K := A.domRestrict W
    have hrange_AW : LinearMap.range AW = LinearMap.range A ⊓ LinearMap.range L := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_inf, Subtype.exists, AW,
        LinearMap.domRestrict_apply, W, Submodule.mem_comap]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hy⟩; exact ⟨x, hy, rfl⟩
    have hker_AW : Module.finrank F (LinearMap.ker AW) = Module.finrank F (LinearMap.ker A) := by
      have hle : LinearMap.ker A ≤ W := fun x hx => by
        show A x ∈ LinearMap.range L
        rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      let e : LinearMap.ker AW ≃ₗ[F] LinearMap.ker A :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker AW
    rw [hrange_AW, hker_AW] at hrn
    omega
  exact ⟨hsup, hinf, hW⟩

/-- Well-definedness of `Tr(γ v)` for `v ∈ (ker L)⊥` and `L γ = A u`. -/
lemma trSum_gamma_indep {L : K →ₗ[F] K} {v : K} (hv : v ∈ orth F K (LinearMap.ker L))
    {γ₁ γ₂ : K} (h : L γ₁ = L γ₂) :
    trSum F K 1 (γ₁ * v) = trSum F K 1 (γ₂ * v) := by
  have hker : γ₁ + γ₂ ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, map_add, h, add_self_K F]
  have h0 := hv (γ₁ + γ₂) hker
  rw [add_mul, map_add, add_eq_zero_iff_eq_K F] at h0
  exact h0

/-- Theorem 4 (`condition2` in arXiv:2612.46533). -/
lemma perm_criterion_trace_form_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L →
        ∃ δ : K, δ ≠ 0 ∧
          δ ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = δ ∧
          (∀ x : K, L x = 0 →
            (∑ i ∈ Finset.range (Module.finrank F K),
              (x * (δ * (u ^ (Fintype.card F ^ k + 1))⁻¹)) ^ (Fintype.card F ^ i)) = 0) ∧
          (∀ γ : K, L γ = A u →
            (∑ i ∈ Finset.range (Module.finrank F K),
              (γ * (δ * (u ^ (Fintype.card F ^ k + 1))⁻¹)) ^ (Fintype.card F ^ i)) ≠
            (∑ i ∈ Finset.range (Module.finrank F K), δ ^ (Fintype.card F ^ i))) := by
  set q := Fintype.card F
  set e := q ^ k + 1
  set d := Nat.gcd k (Module.finrank F K)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hk0
  have hdn : d ∣ Module.finrank F K := Nat.gcd_dvd_right _ _
  rw [perm_criterion_kernel_trace_proof k hk0 hkn A L]
  constructor
  · intro hcrit u hu0 hAu
    rcases hAu with ⟨γ₀, hγ₀⟩
    set U : Submodule F K :=
      (LinearMap.ker (trSum F K d)).map (LinearMap.mulLeft F (u ^ e)) ⊔ LinearMap.ker L
    have hnot : γ₀ + u ^ e ∉ U := by
      intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨w, hw, rfl⟩, z, hz, heq⟩
      apply hcrit u hu0 ⟨γ₀, hγ₀⟩
      refine ⟨w, hw, ?_⟩
      have hL := congrArg L heq
      rw [map_add, LinearMap.mem_ker.mp hz, add_zero, map_add, hγ₀] at hL
      exact hL.symm
    obtain ⟨v, hv_orth, htr_ne⟩ := exists_orth_trace_ne_zero (F := F) hnot
    rw [orth_sup, orth_mul_left (pow_ne_zero e hu0), orth_ker_trSum hd0 hdn] at hv_orth
    rcases hv_orth with ⟨⟨δ, hδ_sub, rfl⟩, hv_kerL⟩
    simp only [LinearMap.mulLeft_apply] at htr_ne hv_kerL ⊢
    have hcomm : (u ^ e)⁻¹ * δ = δ * (u ^ e)⁻¹ := mul_comm _ _
    have htr_split : trSum F K 1 ((γ₀ + u ^ e) * ((u ^ e)⁻¹ * δ)) =
        trSum F K 1 (γ₀ * (δ * (u ^ e)⁻¹)) + trSum F K 1 δ := by
      rw [add_mul, map_add, hcomm]
      congr 1
      have hcancel : u ^ e * (δ * (u ^ e)⁻¹) = δ := by
        calc u ^ e * (δ * (u ^ e)⁻¹) = u ^ e * (u ^ e)⁻¹ * δ := by ring
          _ = δ := by rw [mul_inv_cancel₀ (pow_ne_zero e hu0), one_mul]
      rw [hcancel]
    rw [htr_split, ne_eq, add_eq_zero_iff_eq_K F] at htr_ne
    have hδ0 : δ ≠ 0 := by
      intro h0; subst h0
      simp only [zero_mul, mul_zero, map_zero] at htr_ne
      exact htr_ne trivial
    refine ⟨δ, hδ0, hδ_sub, ?_, ?_⟩
    · intro x hx
      rw [← trSum_one_apply, ← hcomm]
      exact hv_kerL x hx
    · intro γ hγ
      rw [← trSum_one_apply, ← trSum_one_apply]
      have heq_tr : trSum F K 1 (γ * (δ * (u ^ e)⁻¹)) = trSum F K 1 (γ₀ * (δ * (u ^ e)⁻¹)) := by
        rw [← hcomm]
        exact trSum_gamma_indep hv_kerL (hγ.trans hγ₀.symm)
      rw [heq_tr]
      exact htr_ne
  · intro hall u hu0 hAu ⟨w, hw0, hw_eq⟩
    obtain ⟨δ, _, hδ_sub, horth_L, hne_tr⟩ := hall u hu0 hAu
    rcases hAu with ⟨γ, hγ⟩
    have hL0 : L (γ + u ^ e + u ^ e * w) = 0 := by
      rw [map_add, map_add, hγ, hw_eq, add_self_K F]
    have h1 := horth_L (γ + u ^ e + u ^ e * w) hL0
    rw [← trSum_one_apply] at h1
    have hsplit : (γ + u ^ e + u ^ e * w) * (δ * (u ^ e)⁻¹) =
        γ * (δ * (u ^ e)⁻¹) + δ + w * δ := by
      have hcancel : u ^ e * (δ * (u ^ e)⁻¹) = δ := by
        calc u ^ e * (δ * (u ^ e)⁻¹) = u ^ e * (u ^ e)⁻¹ * δ := by ring
          _ = δ := by rw [mul_inv_cancel₀ (pow_ne_zero e hu0), one_mul]
      calc (γ + u ^ e + u ^ e * w) * (δ * (u ^ e)⁻¹)
          = γ * (δ * (u ^ e)⁻¹) + u ^ e * (δ * (u ^ e)⁻¹) + w * (u ^ e * (δ * (u ^ e)⁻¹)) := by ring
        _ = γ * (δ * (u ^ e)⁻¹) + δ + w * δ := by rw [hcancel]
    rw [hsplit, map_add, map_add] at h1
    have hwδ0 : trSum F K 1 (w * δ) = 0 := by
      have hmem : δ ∈ orth F K (LinearMap.ker (trSum F K d)) := by
        rw [orth_ker_trSum hd0 hdn]; exact hδ_sub
      exact hmem w hw0
    rw [hwδ0, add_zero, add_eq_zero_iff_eq_K F] at h1
    exact hne_tr γ hγ (by simpa only [trSum_one_apply] using h1)

/-- Proposition 5 (`minimal_rank` in arXiv:2612.46533):
When `rank L = null A`, `f_{A,L}` permutes `K` iff `IsCompl (range A) (range L)` and
for every nonzero `u ∈ ker A`, `∃ δ ∈ F_{q^d}, δ u^(-e) ∈ (ker L)⊥ ∧ Tr(δ) ≠ 0`. -/
lemma perm_minimal_rank_iff
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hrank : Module.finrank F (LinearMap.range L) = Module.finrank F (LinearMap.ker A)) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      IsCompl (LinearMap.range A) (LinearMap.range L) ∧
      ∀ u : K, u ≠ 0 → A u = 0 →
        ∃ δ : K, δ ∈ subF F K (Nat.gcd k (Module.finrank F K)) ∧
          δ * (u ^ (Fintype.card F ^ k + 1))⁻¹ ∈ orth F K (LinearMap.ker L) ∧
          trSum F K 1 δ ≠ 0 := by
  constructor
  · intro hperm
    obtain ⟨hsup, hinf, _⟩ := finrank_relations_of_perm_proof k hk0 hkn A L hperm
    have hinf0 : LinearMap.range A ⊓ LinearMap.range L = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hcompl : IsCompl (LinearMap.range A) (LinearMap.range L) :=
      ⟨disjoint_iff.mpr hinf0, codisjoint_iff.mpr hsup⟩
    refine ⟨hcompl, fun u hu0 hAu0 => ?_⟩
    have hcrit := (perm_criterion_trace_form_proof k hk0 hkn A L).mp hperm u hu0
      (by rw [hAu0]; exact Submodule.zero_mem _)
    obtain ⟨δ, _, hδd, horth, hne⟩ := hcrit
    refine ⟨δ, hδd, fun x hx => ?_, ?_⟩
    · rw [trSum_one_apply]; exact horth x hx
    · have h0 := hne 0 (by rw [map_zero, hAu0])
      simp only [zero_mul, zero_pow (pow_ne_zero _ Fintype.card_ne_zero), Finset.sum_const_zero] at h0
      rw [trSum_one_apply]
      exact Ne.symm h0
  · rintro ⟨hcompl, hall⟩
    rw [perm_criterion_trace_form_proof k hk0 hkn A L]
    intro u hu0 hAu
    have hAu0 : A u = 0 := by
      have hmem : A u ∈ LinearMap.range A ⊓ LinearMap.range L := ⟨⟨u, rfl⟩, hAu⟩
      rw [disjoint_iff.mp hcompl.1] at hmem
      exact hmem
    obtain ⟨δ, hδd, horth, htr_ne⟩ := hall u hu0 hAu0
    have hδ0 : δ ≠ 0 := by intro h0; subst h0; simp at htr_ne
    refine ⟨δ, hδ0, hδd, fun x hx => by rw [← trSum_one_apply]; exact horth x hx, fun γ hγ => ?_⟩
    have hγ_ker : γ ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hγ, hAu0]
    have h0 : trSum F K 1 (γ * (δ * (u ^ (Fintype.card F ^ k + 1))⁻¹)) = 0 := horth γ hγ_ker
    rw [← trSum_one_apply, ← trSum_one_apply, h0]
    exact Ne.symm htr_ne

/-- Lemma 6 (`realization` in arXiv:2612.46533):
Given `A`, subspaces `U, V` of equal dimension, and an `F`-bilinear map `B : U →ₗ[F] V →ₗ[F] F`
with left radical `ker A` (in particular `ker A ≤ U`), there exists `L : K →ₗ[F] K` with
`A⁻¹(im L) = U`, `(ker L)⊥ = V`, and `Tr(γ v) = algebraMap F K (B u v)` whenever `L γ = A u`. -/
lemma realization_lemma (A : K →ₗ[F] K) (U V : Submodule F K)
    (hdim : Module.finrank F U = Module.finrank F V)
    (B : U →ₗ[F] V →ₗ[F] F)
    (hkerA_le : LinearMap.ker A ≤ U)
    (hrad : ∀ u : U, (∀ v : V, B u v = 0) ↔ A u.1 = 0) :
    ∃ L : K →ₗ[F] K,
      (LinearMap.range L).comap A = U ∧
      orth F K (LinearMap.ker L) = V ∧
      ∀ (u : U) (v : V) (γ : K), L γ = A u.1 →
        trSum F K 1 (γ * v.1) = algebraMap F K (B u v) := by
  classical
  -- Step 1: Construct an injective linear map `φ₀ : A(U) →ₗ[F] Module.Dual F V` via `φ₀(A u)(v) = B u v`.
  set AU : Submodule F K := U.map A
  have hex_pre : ∀ w : AU, ∃ u : U, A u.1 = w.1 := by
    intro ⟨w, hw⟩
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hB_wd : ∀ (u₁ u₂ : U), A u₁.1 = A u₂.1 → B u₁ = B u₂ := by
    intro u₁ u₂ heq
    have hdiff : A (u₁ + u₂).1 = 0 := by
      show A (u₁.1 + u₂.1) = 0; rw [map_add, heq, add_self_K F]
    have h0 := (hrad (u₁ + u₂)).mpr hdiff
    ext v
    have hv := h0 v
    rw [map_add, LinearMap.add_apply] at hv
    have : CharP F 2 := inferInstance
    exact CharTwo.add_eq_zero.mp hv
  let φ₀ : AU →ₗ[F] Module.Dual F V :=
    { toFun := fun w => B (Classical.choose (hex_pre w))
      map_add' := fun w₁ w₂ => by
        set u₁ := Classical.choose (hex_pre w₁)
        set u₂ := Classical.choose (hex_pre w₂)
        set u₁₂ := Classical.choose (hex_pre (w₁ + w₂))
        have h1 : A u₁.1 = w₁.1 := Classical.choose_spec (hex_pre w₁)
        have h2 : A u₂.1 = w₂.1 := Classical.choose_spec (hex_pre w₂)
        have h12 : A u₁₂.1 = (w₁ + w₂).1 := Classical.choose_spec (hex_pre (w₁ + w₂))
        have heq : A u₁₂.1 = A (u₁ + u₂).1 := by
          rw [h12]; show w₁.1 + w₂.1 = A (u₁.1 + u₂.1); rw [map_add, h1, h2]
        rw [hB_wd u₁₂ (u₁ + u₂) heq, map_add]
      map_smul' := fun c w => by
        set u := Classical.choose (hex_pre w)
        set uc := Classical.choose (hex_pre (c • w))
        have hu : A u.1 = w.1 := Classical.choose_spec (hex_pre w)
        have huc : A uc.1 = (c • w).1 := Classical.choose_spec (hex_pre (c • w))
        have heq : A uc.1 = A (c • u).1 := by
          rw [huc]; show c • w.1 = A (c • u.1); rw [map_smul, hu]
        rw [hB_wd uc (c • u) heq, map_smul, RingHom.id_apply] }
  have hφ₀_apply : ∀ u : U, φ₀ ⟨A u.1, Submodule.mem_map_of_mem u.2⟩ = B u := by
    intro u
    exact hB_wd _ u (Classical.choose_spec (hex_pre ⟨A u.1, Submodule.mem_map_of_mem u.2⟩))
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    set u := Classical.choose (hex_pre w)
    have hu : A u.1 = w.1 := Classical.choose_spec (hex_pre w)
    have hBu : ∀ v : V, B u v = 0 := fun v => by
      have := congrArg (fun f : Module.Dual F V => f v) hw
      exact this
    have hAu0 : A u.1 = 0 := (hrad u).mp hBu
    exact Subtype.ext (hu.symm.trans hAu0)
  -- Step 2: Choose complement `C` of `im A`, set `W = C ⊔ AU`, check `dim W = dim V` and `W ⊓ im A = AU`.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range A)
  set W : Submodule F K := C ⊔ AU
  have hAU_le_imA : AU ≤ LinearMap.range A := by
    rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
  have hdisj_CAU : Disjoint C AU := hC.1.symm.mono_right hAU_le_imA
  have hW_inf_imA : W ⊓ LinearMap.range A = AU := by
    apply le_antisymm
    · intro x ⟨hxW, hxA⟩
      rcases Submodule.mem_sup.mp hxW with ⟨c, hc, a, ha, rfl⟩
      have hcA : c ∈ LinearMap.range A := by
        have hsub : (c + a) - a ∈ LinearMap.range A := Submodule.sub_mem _ hxA (hAU_le_imA ha)
        simpa using hsub
      have hc0 : c = 0 := Submodule.disjoint_def.mp hC.1 c hcA hc
      rw [hc0, zero_add]; exact ha
    · exact le_inf le_sup_right hAU_le_imA
  have hdim_AU : Module.finrank F AU + Module.finrank F (LinearMap.ker A) = Module.finrank F U := by
    let Au : U →ₗ[F] K := A.domRestrict U
    have hrange : LinearMap.range Au = AU := by
      ext y; simp [Au, AU, Submodule.mem_map]
    have hker : Module.finrank F (LinearMap.ker Au) = Module.finrank F (LinearMap.ker A) := by
      let e : LinearMap.ker Au ≃ₗ[F] LinearMap.ker A :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hkerA_le x.2⟩, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Au
    rw [hrange, hker] at hrn; omega
  have hdim_C : Module.finrank F C = Module.finrank F (LinearMap.ker A) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) C
    rw [codisjoint_iff.mp hC.2, disjoint_iff.mp hC.1, finrank_top, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    omega
  have hdim_W : Module.finrank F W = Module.finrank F (Module.Dual F V) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C AU
    rw [disjoint_iff.mp hdisj_CAU, finrank_bot, add_zero, hdim_C] at h1
    change Module.finrank F (C ⊔ AU : Submodule F K) = Module.finrank F (Module.Dual F V)
    rw [Subspace.dual_finrank_eq]
    omega
  -- Step 3: Extend `φ₀ : AU → Module.Dual F V` to an isomorphism `φ : W ≃ₗ[F] Module.Dual F V`.
  set R₀ : Submodule F (Module.Dual F V) := LinearMap.range φ₀
  obtain ⟨R₁, hR₁⟩ := Submodule.exists_isCompl R₀
  have hdim_R₀ : Module.finrank F R₀ = Module.finrank F AU :=
    LinearMap.finrank_range_of_inj hφ₀_inj
  have hdim_CR₁ : Module.finrank F C = Module.finrank F R₁ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq R₀ R₁
    rw [codisjoint_iff.mp hR₁.2, disjoint_iff.mp hR₁.1, finrank_top, finrank_bot, add_zero,
      hdim_R₀, Subspace.dual_finrank_eq] at h1
    omega
  have : Module.Free F R₁ := Module.Free.of_basis (Module.Basis.ofVectorSpace F R₁)
  let eCR₁ : C ≃ₗ[F] R₁ := (Module.finBasis F C).equiv (Module.finBasis F R₁) (finCongr hdim_CR₁)
  let eW : (C × AU) ≃ₗ[F] W :=
    LinearEquiv.ofBijective
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun p q => Subtype.ext (by simp; ring)
        map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
      (by
        constructor
        · intro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ heq
          have hv : c₁.1 + a₁.1 = c₂.1 + a₂.1 := congrArg Subtype.val heq
          have hsub : c₁.1 - c₂.1 = a₂.1 - a₁.1 :=
            sub_eq_sub_iff_add_eq_add.mpr (by rw [hv, add_comm])
          have hmem : c₁.1 - c₂.1 ∈ C ⊓ AU :=
            ⟨Submodule.sub_mem C c₁.2 c₂.2, hsub ▸ Submodule.sub_mem AU a₂.2 a₁.2⟩
          rw [disjoint_iff.mp hdisj_CAU] at hmem
          have hc : c₁ = c₂ := Subtype.ext (sub_eq_zero.mp hmem)
          have ha : a₁ = a₂ := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem)).symm
          exact Prod.ext hc ha
        · rintro ⟨x, hx⟩
          rcases Submodule.mem_sup.mp hx with ⟨c, hc, a, ha, rfl⟩
          exact ⟨(⟨c, hc⟩, ⟨a, ha⟩), rfl⟩)
  let φ_pair : (C × AU) →ₗ[F] Module.Dual F V :=
    { toFun := fun p => (eCR₁ p.1).1 + φ₀ p.2
      map_add' := fun p q => by simp; abel
      map_smul' := fun c p => by simp [smul_add] }
  have hφ_pair_inj : Function.Injective φ_pair := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, a⟩ h0
    have hmem : (eCR₁ c).1 ∈ R₀ ⊓ R₁ := by
      refine ⟨?_, (eCR₁ c).2⟩
      have heq : (eCR₁ c).1 = -(φ₀ a) := eq_neg_of_add_eq_zero_left h0
      rw [heq]; exact Submodule.neg_mem R₀ ⟨a, rfl⟩
    rw [disjoint_iff.mp hR₁.1] at hmem
    have hc0 : c = 0 := eCR₁.injective (Subtype.ext (by simpa using hmem))
    have hφa0 : φ₀ a = 0 := by simpa [φ_pair, hc0] using h0
    have ha0 : a = 0 := hφ₀_inj (by rw [hφa0, map_zero])
    exact Prod.ext hc0 ha0
  let φ_lin : W →ₗ[F] Module.Dual F V := φ_pair.comp eW.symm.toLinearMap
  have hφ_inj : Function.Injective φ_lin := hφ_pair_inj.comp eW.symm.injective
  let φ : W ≃ₗ[F] Module.Dual F V :=
    LinearEquiv.ofBijective φ_lin
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_W).mp hφ_inj⟩
  have hφ_on_AU : ∀ a : AU, φ ⟨a.1, Submodule.mem_sup_right a.2⟩ = φ₀ a := by
    intro a
    have hpre : eW.symm ⟨a.1, Submodule.mem_sup_right a.2⟩ = (0, a) := by
      apply eW.injective
      rw [eW.apply_symm_apply]
      apply Subtype.ext
      change a.1 = 0 + a.1; rw [zero_add]
    change φ_pair (eW.symm ⟨a.1, Submodule.mem_sup_right a.2⟩) = φ₀ a
    rw [hpre]
    simp [φ_pair]
  -- Step 4: Construct `ψ : K →ₗ[F] Module.Dual F V` (`ψ(x)(v) = Tr(x * v)`) and set `L = subtype_W ∘ φ⁻¹ ∘ ψ`.
  let ψ : K →ₗ[F] Module.Dual F V :=
    (Submodule.dualRestrict V).comp (traceToDual F K).toLinearMap
  have hψ_ker : LinearMap.ker ψ = orth F K V := by
    ext x
    rw [LinearMap.mem_ker, mem_orth]
    constructor
    · intro hx v hv
      have h0 : ψ x ⟨v, hv⟩ = 0 := by rw [hx]; rfl
      change Algebra.trace F K (v * x) = 0 at h0
      rw [trSum_one_eq_algebraMap_trace, h0, map_zero]
    · intro hx
      ext ⟨v, hv⟩
      change Algebra.trace F K (v * x) = 0
      apply FaithfulSMul.algebraMap_injective F K
      rw [map_zero, ← trSum_one_eq_algebraMap_trace]
      exact hx v hv
  have hψ_surj : Function.Surjective ψ := by
    intro f
    obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
    let g : Module.Dual F K := f.comp (Submodule.projectionOnto V V' hV')
    refine ⟨(traceToDual F K).symm g, ?_⟩
    ext ⟨v, hv⟩
    change (traceToDual F K ((traceToDual F K).symm g)) v = f ⟨v, hv⟩
    rw [(traceToDual F K).apply_symm_apply g]
    change f (Submodule.projectionOnto V V' hV' (⟨v, hv⟩ : V)) = f ⟨v, hv⟩
    rw [Submodule.projectionOnto_apply_left hV' ⟨v, hv⟩]
  let L : K →ₗ[F] K := W.subtype.comp (φ.symm.toLinearMap.comp ψ)
  have hL_range : LinearMap.range L = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact (φ.symm (ψ x)).2
    · intro w hw
      obtain ⟨x, hx⟩ := hψ_surj (φ ⟨w, hw⟩)
      refine ⟨x, ?_⟩
      change (φ.symm (ψ x)).1 = w
      rw [hx, φ.symm_apply_apply]
  have hL_ker : LinearMap.ker L = orth F K V := by
    ext x
    simp only [LinearMap.mem_ker, L, LinearMap.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _ φ.symm.injective]
    rw [← LinearMap.mem_ker, hψ_ker]
  refine ⟨L, ?_, ?_, ?_⟩
  · ext x
    simp only [Submodule.mem_comap, hL_range]
    constructor
    · intro hxW
      have hxAU : A x ∈ AU := by
        rw [← hW_inf_imA]; exact ⟨hxW, ⟨x, rfl⟩⟩
      rcases Submodule.mem_map.mp hxAU with ⟨u, hu, heq⟩
      have hdiff : x - u ∈ LinearMap.ker A := by
        rw [LinearMap.mem_ker, map_sub, heq, sub_self]
      have hadd : x = (x - u) + u := by ring
      rw [hadd]
      exact Submodule.add_mem U (hkerA_le hdiff) hu
    · intro hxU
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hxU)
  · rw [hL_ker, orth_orth]
  · intro u v γ hγ
    have hLγ : (φ.symm (ψ γ)).1 = A u.1 := hγ
    have hφeq : ψ γ = φ ⟨A u.1, Submodule.mem_sup_right (Submodule.mem_map_of_mem u.2)⟩ := by
      have hsub : φ.symm (ψ γ) = ⟨A u.1, Submodule.mem_sup_right (Submodule.mem_map_of_mem u.2)⟩ :=
        Subtype.ext hLγ
      rw [← hsub, φ.apply_symm_apply]
    rw [hφ_on_AU ⟨A u.1, Submodule.mem_map_of_mem u.2⟩, hφ₀_apply u] at hφeq
    have hv := congrArg (fun f : Module.Dual F V => f v) hφeq
    change Algebra.trace F K (v.1 * γ) = B u v at hv
    rw [trSum_one_eq_algebraMap_trace, mul_comm, hv]

/-- Theorem 5 (`condition_d1` in arXiv:2612.46533):
Coprime case `gcd(k, n) = 1`. -/
lemma perm_criterion_coprime_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (hcop : Nat.gcd k (Module.finrank F K) = 1)
    (A L : K →ₗ[F] K) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      ((fun u : K => (u ^ (Fintype.card F ^ k + 1))⁻¹) '' {u : K | A u ∈ LinearMap.range L} =
        {v : K | ∀ x : K, L x = 0 →
          (∑ i ∈ Finset.range (Module.finrank F K), (x * v) ^ (Fintype.card F ^ i)) = 0}) ∧
      ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L → ∀ γ : K, L γ = A u →
        (Even (Module.finrank F K) →
          (∑ i ∈ Finset.range (Module.finrank F K),
            (γ * (u ^ (Fintype.card F ^ k + 1))⁻¹) ^ (Fintype.card F ^ i)) ≠ 0) ∧
        (Odd (Module.finrank F K) →
          (∑ i ∈ Finset.range (Module.finrank F K),
            (γ * (u ^ (Fintype.card F ^ k + 1))⁻¹) ^ (Fintype.card F ^ i)) = 0) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set e := q ^ k + 1
  set W : Submodule F K := (LinearMap.range L).comap A
  set V : Submodule F K := orth F K (LinearMap.ker L)
  have htr1 : trSum F K 1 (1 : K) = if Even n then 0 else 1 := by
    have := trSum_of_mem_subF (F := F) (K := K) (m := 1) (subF_one_mem 1)
    simpa only [Nat.div_one] using this
  have hV_set : (V : Set K) =
      {v : K | ∀ x : K, L x = 0 →
        (∑ i ∈ Finset.range n, (x * v) ^ (q ^ i)) = 0} := by
    ext v; simp [V, mem_orth, trSum_one_apply, q, n]
  have hW_set : (W : Set K) = {u : K | A u ∈ LinearMap.range L} := rfl
  -- Helper: scaling `u` by `c ∈ F^*` scales `B(u, u^(-e))` by `c^(-1)`.
  have hscale : ∀ (u : K) (c : F) (γ : K), c ≠ 0 → L γ = A u →
      trSum F K 1 ((c • γ) * (((c • u) ^ e)⁻¹)) =
        algebraMap F K c⁻¹ * trSum F K 1 (γ * (u ^ e)⁻¹) := by
    intro u c γ hc _
    have hce : (c • u) ^ e = algebraMap F K (c ^ 2) * u ^ e := by
      rw [Algebra.smul_def, mul_pow]
      have hcq : (algebraMap F K c) ^ e = algebraMap F K (c ^ 2) := by
        dsimp only [e]
        rw [pow_succ, pow_q_algebraMap (F := F) (K := K), map_pow, sq]
      rw [hcq]
    have hmul : (c • γ) * ((c • u) ^ e)⁻¹ = algebraMap F K c⁻¹ * (γ * (u ^ e)⁻¹) := by
      rw [hce, mul_inv, Algebra.smul_def, map_pow, sq, mul_inv, map_inv₀]
      have hcK : algebraMap F K c ≠ 0 := by
        intro h0; exact hc ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
      calc algebraMap F K c * γ * ((algebraMap F K c)⁻¹ * (algebraMap F K c)⁻¹ * (u ^ e)⁻¹)
          = (algebraMap F K c * (algebraMap F K c)⁻¹) * (algebraMap F K c)⁻¹ * (γ * (u ^ e)⁻¹) := by ring
        _ = (algebraMap F K c)⁻¹ * (γ * (u ^ e)⁻¹) := by rw [mul_inv_cancel₀ hcK, one_mul]
    rw [hmul, trSum_mul_left_of_mem_subF (m := 1) ((mem_subF_one_iff _).mpr ⟨c⁻¹, rfl⟩)]
  constructor
  · intro hperm
    have hcrit := (perm_criterion_trace_form_proof k hk0 hkn A L).mp hperm
    have hdim_W : Module.finrank F W = Module.finrank F (LinearMap.range L) :=
      (finrank_relations_of_perm_proof k hk0 hkn A L hperm).2.2
    have hdim_V : Module.finrank F V = Module.finrank F (LinearMap.range L) := by
      have h1 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
      have h2 := LinearMap.finrank_range_add_finrank_ker L
      change Module.finrank F (orth F K (LinearMap.ker L)) = Module.finrank F (LinearMap.range L)
      omega
    have hmaps : ∀ u ∈ W, (u ^ e)⁻¹ ∈ V := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; rw [zero_pow (Nat.succ_ne_zero _), inv_zero]; exact Submodule.zero_mem V
      · obtain ⟨δ, hδ0, hδ1, horth, _⟩ := hcrit u hu0 hu
        rw [hcop] at hδ1
        obtain ⟨c, hc⟩ := (mem_subF_one_iff δ).mp hδ1
        have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hδ0 hc.symm
        have hv : δ * (u ^ e)⁻¹ ∈ V := fun x hx => by
          rw [trSum_one_apply]; exact horth x hx
        have hsmul : c⁻¹ • (δ * (u ^ e)⁻¹) ∈ V := Submodule.smul_mem V c⁻¹ hv
        have heq : c⁻¹ • (δ * (u ^ e)⁻¹) = (u ^ e)⁻¹ := by
          rw [Algebra.smul_def, ← hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
        rwa [heq] at hsmul
    have hB : ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L → ∀ γ : K, L γ = A u →
        (Even n → trSum F K 1 (γ * (u ^ e)⁻¹) ≠ 0) ∧
        (Odd n → trSum F K 1 (γ * (u ^ e)⁻¹) = 0) := by
      intro u hu0 hAu γ hγ
      have hne1 : ∀ (u' : K), u' ≠ 0 → A u' ∈ LinearMap.range L → ∀ γ' : K, L γ' = A u' →
          trSum F K 1 (γ' * (u' ^ e)⁻¹) ≠ trSum F K 1 (1 : K) := by
        intro u' hu'0 hAu' γ' hγ'
        obtain ⟨δ, hδ0, hδ1, _, hne⟩ := hcrit u' hu'0 hAu'
        rw [hcop] at hδ1
        obtain ⟨c, hc⟩ := (mem_subF_one_iff δ).mp hδ1
        have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hδ0 hc.symm
        have hneq := hne γ' hγ'
        rw [← trSum_one_apply, ← trSum_one_apply] at hneq
        have hmul1 : γ' * (δ * (u' ^ e)⁻¹) = δ * (γ' * (u' ^ e)⁻¹) := by ring
        rw [hmul1, trSum_mul_left_of_mem_subF (m := 1) hδ1,
          show trSum F K 1 δ = δ * trSum F K 1 (1 : K) by
            rw [← trSum_mul_left_of_mem_subF (m := 1) hδ1, mul_one]] at hneq
        intro heq; apply hneq; rw [heq]
      constructor
      · intro hev
        have h := hne1 u hu0 hAu γ hγ
        rw [htr1, ite_eq_left_iff.mpr (fun hn => (hn hev).elim)] at h
        exact h
      · intro hodd
        by_contra hnz
        have hmem_F : trSum F K 1 (γ * (u ^ e)⁻¹) ∈ subF F K 1 :=
          trSum_mem_subF (m := 1) (by decide) (one_dvd _) _
        obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp hmem_F
        have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hnz hc.symm
        have hcu0 : c • u ≠ 0 := smul_ne_zero hc0 hu0
        have hAcu : A (c • u) ∈ LinearMap.range L := by
          rw [map_smul]; exact Submodule.smul_mem _ c hAu
        have hLcγ : L (c • γ) = A (c • u) := by rw [map_smul, map_smul, hγ]
        have hval := hscale u c γ hc0 hγ
        rw [← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hval
        have hne_c := hne1 (c • u) hcu0 hAcu (c • γ) hLcγ
        have htr1_odd : trSum F K 1 (1 : K) = 1 := by
          rw [htr1]; exact ite_eq_right_iff.mpr (fun hev => ((Nat.not_even_iff_odd.mpr hodd) hev).elim)
        rw [hval, htr1_odd] at hne_c
        exact hne_c rfl
    -- Prove `π` is injective on `W`.
    have hinj : Set.InjOn (fun u : K => (u ^ e)⁻¹) (W : Set K) := by
      intro u hu v hv huv
      dsimp only at huv
      have heq_pow : u ^ e = v ^ e := inv_injective huv
      rcases Nat.even_or_odd n with hev | hodd
      · by_contra hne
        have hu0 : u ≠ 0 := by
          intro h0; subst h0; rw [zero_pow (Nat.succ_ne_zero _)] at heq_pow
          exact hne (by by_contra hv0; exact pow_ne_zero _ (Ne.symm hv0) heq_pow.symm)
        have hv0 : v ≠ 0 := by
          intro h0; subst h0; rw [zero_pow (Nat.succ_ne_zero _)] at heq_pow
          exact pow_ne_zero _ hu0 heq_pow
        set α := u⁻¹ * v
        have hα0 : α ≠ 0 := mul_ne_zero (inv_ne_zero hu0) hv0
        have hα_ne1 : α ≠ 1 := by
          intro h1; exact hne (calc u = u * (u⁻¹ * v) := by change u = u * α; rw [h1, mul_one]
            _ = v := mul_inv_cancel_left₀ hu0 v)
        have heven_q : Even (n / Nat.gcd k n) := by rw [hcop, Nat.div_one]; exact hev
        have hαq1 : α ^ (q + 1) = 1 := by
          have := (pow_e_eq_iff_of_even_quot (F := F) hk0 heven_q hu0 hv0).mp heq_pow
          rwa [hcop, pow_one] at this
        have hα_sub2 : α ∈ subF F K 2 := by
          rw [mem_subF]
          have hq2 : q ^ 2 = (q + 1) * (q - 1) + 1 := by
            have h1 : 1 ≤ q := card_F_pos (F := F)
            zify [h1]; ring
          rw [hq2, pow_succ, pow_mul, hαq1, one_pow, one_mul]
        have hα_notF : α ∉ subF F K 1 := by
          intro hF
          have hαq : α ^ q = α := by rw [mem_subF, pow_one] at hF; exact hF
          have hα2 : α ^ 2 = 1 := by
            have : α ^ (q + 1) = α ^ q * α := pow_succ α q
            rw [hαq, ← sq] at this; exact this.symm.trans hαq1
          have hα1 : α = 1 := (pow_two_bijective F).1 (by dsimp only; rw [hα2, one_pow])
          exact hα_ne1 hα1
        -- `u * t ∈ W` for every `t ∈ subF F K 2`, since `{1, α}` spans `subF F K 2` over `F`!
        have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hev
        have hspan2 : ∀ t ∈ subF F K 2, u * t ∈ W := by
          have hspan_eq : Submodule.span F ({(1 : K), α} : Set K) = subF F K 2 := by
            apply Submodule.eq_of_le_of_finrank_eq
            · rw [Submodule.span_le]; intro z hz
              rcases hz with rfl | rfl
              · exact subF_one_mem 2
              · exact hα_sub2
            · rw [finrank_subF_of_dvd (by decide) h2dvd]
              have hind : LinearIndependent F ![(1 : K), α] := by
                rw [linearIndependent_fin2]
                refine ⟨hα0, fun c hc => ?_⟩
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
                have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc
                apply hα_notF
                rw [mem_subF_one_iff]
                refine ⟨c⁻¹, ?_⟩
                have hcK : algebraMap F K c ≠ 0 := fun h0 =>
                  hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
                rw [Algebra.smul_def] at hc
                rw [map_inv₀]
                calc (algebraMap F K c)⁻¹ = (algebraMap F K c)⁻¹ * (algebraMap F K c * α) := by rw [hc, mul_one]
                  _ = α := inv_mul_cancel_left₀ hcK α
              have hsp : Submodule.span F ({(1 : K), α} : Set K) =
                  Submodule.span F (Set.range ![(1 : K), α]) := by
                congr 1; ext z; simp; tauto
              rw [hsp, finrank_span_eq_card hind, Fintype.card_fin]
          intro t ht
          rw [← hspan_eq, Submodule.mem_span_pair] at ht
          rcases ht with ⟨c₁, c₂, rfl⟩
          have hmul : u * (c₁ • (1 : K) + c₂ • α) = c₁ • u + c₂ • v := by
            rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm]
            have : u * α = v := mul_inv_cancel_left₀ hu0 v
            rw [this]
          rw [hmul]
          exact Submodule.add_mem W (Submodule.smul_mem W c₁ hu) (Submodule.smul_mem W c₂ hv)
        -- Find nonzero `t ∈ subF F K 2` such that `B(u * t, u^(-e)) = 0`!
        let ψu : subF F K 2 →ₗ[F] F :=
          { toFun := fun t =>
              Algebra.trace F K (Classical.choose (hspan2 t.1 t.2) * (u ^ e)⁻¹)
            map_add' := fun t₁ t₂ => by
              have hγ1 := Classical.choose_spec (hspan2 t₁.1 t₁.2)
              have hγ2 := Classical.choose_spec (hspan2 t₂.1 t₂.2)
              have hγ12 := Classical.choose_spec (hspan2 (t₁ + t₂).1 (t₁ + t₂).2)
              have hL_eq : L (Classical.choose (hspan2 (t₁ + t₂).1 (t₁ + t₂).2)) =
                  L (Classical.choose (hspan2 t₁.1 t₁.2) + Classical.choose (hspan2 t₂.1 t₂.2)) := by
                rw [map_add, hγ1, hγ2, hγ12, ← map_add, ← mul_add]; rfl
              apply FaithfulSMul.algebraMap_injective F K
              rw [map_add, ← trSum_one_eq_algebraMap_trace, ← trSum_one_eq_algebraMap_trace,
                ← trSum_one_eq_algebraMap_trace, ← map_add, ← add_mul]
              exact trSum_gamma_indep (hmaps u hu) hL_eq
            map_smul' := fun c t => by
              have hγ := Classical.choose_spec (hspan2 t.1 t.2)
              have hγc := Classical.choose_spec (hspan2 (c • t).1 (c • t).2)
              have hL_eq : L (Classical.choose (hspan2 (c • t).1 (c • t).2)) =
                  L (c • Classical.choose (hspan2 t.1 t.2)) := by
                rw [map_smul, hγ, hγc, ← map_smul]; congr 1
                show u * (c • t.1) = c • (u * t.1); rw [mul_smul_comm]
              apply FaithfulSMul.algebraMap_injective F K
              rw [RingHom.id_apply, smul_eq_mul, map_mul (algebraMap F K), ← Algebra.smul_def,
                ← trSum_one_eq_algebraMap_trace, ← trSum_one_eq_algebraMap_trace,
                ← map_smul, ← smul_mul_assoc]
              exact trSum_gamma_indep (hmaps u hu) hL_eq }
        have hker_pos : 0 < Module.finrank F (LinearMap.ker ψu) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψu
          rw [finrank_subF_of_dvd (by decide) h2dvd] at hrn
          have hle1 : Module.finrank F (LinearMap.range ψu) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range ψu)
          omega
        have hker_ne : LinearMap.ker ψu ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨⟨t, ht_sub⟩, ht_ker, ht0_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have ht0 : t ≠ 0 := fun h => ht0_sub (Subtype.ext h)
        -- `t^e = t^(q+1) ∈ F^*` because `k` is odd (since `gcd(k, n) = 1` and `n` is even) and `t ∈ F_{q^2}`!
        have hk_odd : Odd k := by
          by_contra hk_not
          have hk_ev : Even k := Nat.not_odd_iff_even.mp hk_not
          have h2g : 2 ∣ Nat.gcd k n := Nat.dvd_gcd (even_iff_two_dvd.mp hk_ev) h2dvd
          rw [hcop] at h2g; omega
        have hte_eq : t ^ e = t ^ (q + 1) := by
          rcases hk_odd with ⟨s, hs⟩
          have htpow : ∀ m : ℕ, t ^ (q ^ (2 * m + 1)) = t ^ q := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              have hexp : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by ring
              rw [hexp, pow_add, pow_mul, ht_sub, ih]
          have htqk : t ^ (q ^ k) = t ^ q := by rw [hs]; exact htpow s
          simp only [e, pow_succ, htqk]
        have hte_F : t ^ e ∈ subF F K 1 := by
          rw [hte_eq, mem_subF, pow_one]
          have h1 : (t ^ (q + 1)) ^ q = t ^ (q ^ 2) * t ^ q := by
            rw [pow_succ, mul_pow, ← pow_mul, sq]
          calc (t ^ (q + 1)) ^ q = t ^ (q ^ 2) * t ^ q := h1
            _ = t * t ^ q := by rw [ht_sub]
            _ = t ^ (q + 1) := by rw [pow_succ, mul_comm]
        have hte_ne0 : t ^ e ≠ 0 := pow_ne_zero e ht0
        have hut0 : u * t ≠ 0 := mul_ne_zero hu0 ht0
        have hutW : u * t ∈ W := hspan2 t ht_sub
        set γt := Classical.choose (hspan2 t ht_sub)
        have hγt : L γt = A (u * t) := Classical.choose_spec (hspan2 t ht_sub)
        have hB0 : trSum F K 1 (γt * ((u * t) ^ e)⁻¹) = 0 := by
          rw [mul_pow, mul_inv, mul_comm ((u ^ e)⁻¹), ← mul_assoc, mul_comm γt, mul_assoc,
            trSum_mul_left_of_mem_subF (m := 1) (subF_inv_mem hte_F)]
          have htr0 : trSum F K 1 (γt * (u ^ e)⁻¹) = 0 := by
            rw [trSum_one_eq_algebraMap_trace]
            have h0 : ψu ⟨t, ht_sub⟩ = 0 := ht_ker
            change Algebra.trace F K (γt * (u ^ e)⁻¹) = 0 at h0
            rw [h0, map_zero]
          rw [htr0, mul_zero]
        exact (hB (u * t) hut0 hutW γt hγt).1 hev hB0
      · have hodd_q : Odd (n / Nat.gcd k n) := by rw [hcop, Nat.div_one]; exact hodd
        exact (pow_e_bijective_of_odd_quot (F := F) hk0 hodd_q).1 heq_pow
    -- Since `π` maps `W` injectively into `V` and `|W| = |V|`, `π(W) = V`.
    have hcard_WV : Nat.card W = Nat.card V := by
      have h1 : Nat.card W = q ^ Module.finrank F W := by
        simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := W)
      have h2 : Nat.card V = q ^ Module.finrank F V := by
        simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := V)
      rw [h1, h2, hdim_W, hdim_V]
    have himg : (fun u : K => (u ^ e)⁻¹) '' (W : Set K) = (V : Set K) := by
      let g : W → V := fun u => ⟨(u.1 ^ e)⁻¹, hmaps u.1 u.2⟩
      have hginj : Function.Injective g := fun a b hab =>
        Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
      have hgsurj : Function.Surjective g := by
        have hcard_eq : Fintype.card W = Fintype.card V := by
          simpa only [Nat.card_eq_fintype_card] using hcard_WV
        exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩ |>.2
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hmaps u hu
      · intro hv
        obtain ⟨⟨u, hu⟩, hgu⟩ := hgsurj ⟨v, hv⟩
        exact ⟨u, hu, congrArg Subtype.val hgu⟩
    refine ⟨by rw [← hW_set, ← hV_set]; exact himg, fun u hu0 hAu γ hγ => ?_⟩
    have hBu := hB u hu0 hAu γ hγ
    simpa only [trSum_one_apply] using hBu
  · rintro ⟨himg, hB⟩
    rw [perm_criterion_trace_form_proof k hk0 hkn A L]
    intro u hu0 hAu
    refine ⟨1, one_ne_zero, one_pow _, ?_, ?_⟩
    · intro x hx
      have hv : (u ^ e)⁻¹ ∈ (V : Set K) := by
        rw [hV_set, ← himg]; exact ⟨u, hAu, rfl⟩
      rw [one_mul]
      have := hv x hx
      rwa [trSum_one_apply] at this
    · intro γ hγ
      rw [one_mul, ← trSum_one_apply, ← trSum_one_apply, htr1]
      rcases Nat.even_or_odd n with hev | hodd
      · rw [ite_eq_left_iff.mpr (fun h => (h hev).elim)]
        have := (hB u hu0 hAu γ hγ).1 hev
        rwa [← trSum_one_apply] at this
      · rw [ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd) h).elim)]
        have := (hB u hu0 hAu γ hγ).2 hodd
        rw [← trSum_one_apply] at this
        rw [this]; exact zero_ne_one

/-- Proposition 11 (`condition_odd` in arXiv:2612.46533):
When `n` is odd and `gcd(k, n) = 1`, if `f_{A,L}` permutes `K`, then `rank L ≠ null A + 1`. -/
lemma condition_odd_rank_ne_null_add_one
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (hodd : Odd (Module.finrank F K))
    (hcop : Nat.gcd k (Module.finrank F K) = 1)
    (A L : K →ₗ[F] K)
    (hperm : Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1)))) :
    Module.finrank F (LinearMap.range L) ≠ Module.finrank F (LinearMap.ker A) + 1 := by
  classical
  intro heq
  set q := Fintype.card F
  set e := q ^ k + 1
  set r := Module.finrank F (LinearMap.range L)
  set W : Submodule F K := (LinearMap.range L).comap A
  set V : Submodule F K := orth F K (LinearMap.ker L)
  have hdim_W : Module.finrank F W = r :=
    (finrank_relations_of_perm_proof k hk0 hkn A L hperm).2.2
  have hdim_V : Module.finrank F V = r := by
    have h1 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    change Module.finrank F (orth F K (LinearMap.ker L)) = Module.finrank F (LinearMap.range L)
    omega
  obtain ⟨himg, hB⟩ := (perm_criterion_coprime_proof k hk0 hkn hcop A L).mp hperm
  -- Pick `u₀ ∈ W \ ker A`.
  have hker_lt_W : LinearMap.ker A < W := by
    refine lt_of_le_of_ne (fun x hx => by
      show A x ∈ LinearMap.range L; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _) ?_
    intro hEq; rw [hEq, hdim_W] at heq; omega
  obtain ⟨u₀, hu₀W, hu₀_nker⟩ := IsConcreteLE.exists_of_lt hker_lt_W
  have hAu₀_ne : A u₀ ≠ 0 := hu₀_nker
  obtain ⟨γ₀, hγ₀⟩ := hu₀W
  -- Define linear functional `f₀ : V →ₗ[F] F`, `f₀(v) = Algebra.trace F K (γ₀ * v)`.
  let f₀ : V →ₗ[F] F :=
    { toFun := fun v => Algebra.trace F K (γ₀ * v.1)
      map_add' := fun v₁ v₂ => by simp [mul_add, map_add]
      map_smul' := fun c v => by simp [map_smul] }
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hγ₀_orth : γ₀ ∈ orth F K V := by
      intro v hv
      rw [mul_comm, trSum_one_eq_algebraMap_trace]
      have := congrArg (fun g : V →ₗ[F] F => g ⟨v, hv⟩) h0
      change Algebra.trace F K (γ₀ * v) = 0 at this
      rw [this, map_zero]
    rw [orth_orth] at hγ₀_orth
    exact hAu₀_ne (hγ₀.symm.trans hγ₀_orth)
  set H : Submodule F V := LinearMap.ker f₀
  have hdim_H : Module.finrank F H = r - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f₀
    have hrange1 : Module.finrank F (LinearMap.range f₀) = 1 := by
      have hle : Module.finrank F (LinearMap.range f₀) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range f₀)
      have hpos : 0 < Module.finrank F (LinearMap.range f₀) := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range f₀ = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
        apply hf₀_ne; ext v
        have : f₀ v ∈ (⊥ : Submodule F F) := hbot ▸ ⟨v, rfl⟩
        exact this
      omega
    rw [hrange1, hdim_V] at hrn
    change Module.finrank F (LinearMap.ker f₀) = r - 1
    omega
  -- Every `u ∈ W \ ker A` writes as `u = c • u₀ + z` with `c ∈ F^*`, `z ∈ ker A`.
  have hspan_W : LinearMap.ker A ⊔ Submodule.span F {u₀} = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le (fun x hx => by
        show A x ∈ LinearMap.range L; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨γ₀, hγ₀⟩))
    · have hdisj : LinearMap.ker A ⊓ Submodule.span F {u₀} = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hxk, hxs⟩
        rcases Submodule.mem_span_singleton.mp hxs with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hu₀_nker
          have hxk' : A (c • u₀) = 0 := hxk
          rw [map_smul] at hxk'
          exact (smul_eq_zero.mp hxk').resolve_left hc
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) (Submodule.span F {u₀})
      have hu₀0 : u₀ ≠ 0 := fun h => hAu₀_ne (by rw [h, map_zero])
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hu₀0] at h1
      rw [hdim_W]; omega
  have hmaps_H : ∀ u ∈ W, u ∉ LinearMap.ker A →
      ∃ hv : (u ^ e)⁻¹ ∈ V, (⟨(u ^ e)⁻¹, hv⟩ : V) ∈ H := by
    intro u huW hu_nker
    have hv : (u ^ e)⁻¹ ∈ V := by
      have : (u ^ e)⁻¹ ∈ {v : K | ∀ x : K, L x = 0 →
          (∑ i ∈ Finset.range (Module.finrank F K), (x * v) ^ (q ^ i)) = 0} := by
        rw [← himg]; exact ⟨u, huW, rfl⟩
      intro x hx; rw [trSum_one_apply]; exact this x hx
    refine ⟨hv, ?_⟩
    rw [← hspan_W] at huW
    rcases Submodule.mem_sup.mp huW with ⟨z, hz, _, hsu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hsu with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by
      intro h0; subst h0; simp [hz] at hu_nker
    have hu0 : z + c • u₀ ≠ 0 := fun h => hu_nker (by rw [h]; exact Submodule.zero_mem _)
    have hL_eq : L (c • γ₀) = A (z + c • u₀) := by
      rw [map_add, LinearMap.mem_ker.mp hz, zero_add, map_smul, map_smul, hγ₀]
    have hB0 := (hB (z + c • u₀) hu0 (by rw [← hL_eq]; exact ⟨c • γ₀, rfl⟩) (c • γ₀) hL_eq).2 hodd
    rw [← trSum_one_apply, trSum_one_eq_algebraMap_trace, smul_mul_assoc, map_smul,
      smul_eq_mul, map_mul, mul_eq_zero] at hB0
    have hcK : algebraMap F K c ≠ 0 := fun h =>
      hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h)
    have htr0 := hB0.resolve_left hcK
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp htr0
  -- Compare cardinalities: `|W \ ker A| = q^r - q^(r-1) ≤ |H| - 1 = q^(r-1) - 1`, impossible since `q ≥ 2`!
  have hodd_q : Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)) := by
    rw [hcop, Nat.div_one]; exact hodd
  have hpow_inj : Function.Injective (fun u : K => (u ^ e)⁻¹) :=
    inv_injective.comp (pow_e_bijective_of_odd_quot (F := F) hk0 hodd_q).1
  set S : Finset K := Finset.univ.filter fun u : K => u ∈ W ∧ u ∉ LinearMap.ker A
  set T : Finset K := Finset.univ.filter fun v : K => v ≠ 0 ∧ ∃ hv : v ∈ V, (⟨v, hv⟩ : V) ∈ H
  have hS_card : S.card = q ^ r - q ^ (r - 1) := by
    have hW_card : (Finset.univ.filter fun u : K => u ∈ W).card = q ^ r := by
      have h1 : Nat.card W = q ^ r := by
        rw [← hdim_W]; simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := W)
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter fun u : K => u ∈ W)
        (fun x => by simp)] at h1
      exact h1
    have hK_card : (Finset.univ.filter fun u : K => u ∈ LinearMap.ker A).card = q ^ (r - 1) := by
      have h1 : Nat.card (LinearMap.ker A) = q ^ (r - 1) := by
        have hkr : Module.finrank F (LinearMap.ker A) = r - 1 := by omega
        rw [← hkr]
        simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker A)
      rw [Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (Finset.univ.filter fun u : K => u ∈ LinearMap.ker A)
        (fun x => by simp)] at h1
      exact h1
    have hsub : (Finset.univ.filter fun u : K => u ∈ LinearMap.ker A) ⊆
        (Finset.univ.filter fun u : K => u ∈ W) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact le_of_lt hker_lt_W hx
    have hS_eq : S = (Finset.univ.filter fun u : K => u ∈ W) \
        (Finset.univ.filter fun u : K => u ∈ LinearMap.ker A) := by
      ext x; simp [S]
    rw [hS_eq, Finset.card_sdiff_of_subset hsub, hW_card, hK_card]
  have hT_card : T.card ≤ q ^ (r - 1) - 1 := by
    have hH_card : (Finset.univ.filter fun v : K => ∃ hv : v ∈ V, (⟨v, hv⟩ : V) ∈ H).card = q ^ (r - 1) := by
      have h1 : Nat.card H = q ^ (r - 1) := by
        rw [← hdim_H]; simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := H)
      rw [Nat.card_eq_fintype_card] at h1
      rw [← h1]
      refine Finset.card_bij (fun v hv =>
        let h' := (Finset.mem_filter.mp hv).2
        (⟨⟨v, h'.1⟩, h'.2⟩ : H))
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ _ v₂ _ heq => congrArg (fun x : H => x.1.1) heq)
        (fun ⟨⟨v, hv⟩, hH⟩ _ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hH⟩, rfl⟩)
    have h0_mem : (0 : K) ∈ Finset.univ.filter fun v : K => ∃ hv : v ∈ V, (⟨v, hv⟩ : V) ∈ H := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Submodule.zero_mem V, Submodule.zero_mem H⟩
    have hT_eq : T = (Finset.univ.filter fun v : K => ∃ hv : v ∈ V, (⟨v, hv⟩ : V) ∈ H).erase 0 := by
      ext v; simp [T]
    rw [hT_eq, Finset.card_erase_of_mem h0_mem, hH_card]
  have hS_le_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun u : K => (u ^ e)⁻¹) ?_ (fun a _ b _ h => hpow_inj h)
    intro u hu
    rw [Finset.mem_coe] at hu ⊢
    rcases (Finset.mem_filter.mp hu).2 with ⟨huW, hu_nker⟩
    have hu0 : u ≠ 0 := fun h => hu_nker (by rw [h]; exact Submodule.zero_mem _)
    obtain ⟨hv, hH⟩ := hmaps_H u huW hu_nker
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero (pow_ne_zero e hu0), hv, hH⟩
  have h2le : 2 ≤ q := one_lt_card_F (F := F)
  have hr1 : 1 ≤ r := by omega
  have hqr : q ^ r = q * q ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 1 ≤ q ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have h2mul : 2 * q ^ (r - 1) ≤ q * q ^ (r - 1) := Nat.mul_le_mul_right _ h2le
  omega

end GeneralCriteria

end EvenCharPermPoly
