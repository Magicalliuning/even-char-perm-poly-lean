module

import EvenCharPermPoly
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

public section

namespace EvenCharPermPoly

/-- Theorem 1 (`condition1` in arXiv:2612.46533):
For a finite field extension `K / F` of characteristic `2` with `q = |F|`, `n = [K : F]`,
`0 < k < n`, `d = gcd(k, n)`, `e = q^k + 1`, and `F`-linear endomorphisms `A, L : K →ₗ[F] K`,
`f_{A,L}(x) = A(x) + L(x^e)` permutes `K` if and only if for every nonzero `u ∈ A⁻¹(im L)`,
`A(u) + L(u^e) ∉ L(u^e · ker Tr_d)`. -/
theorem perm_criterion_kernel_trace
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L →
        ¬ ∃ w : K,
          (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
            w ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i))) = 0 ∧
          A u + L (u ^ (Fintype.card F ^ k + 1)) = L (u ^ (Fintype.card F ^ k + 1) * w) := by
  exact perm_criterion_kernel_trace_proof k hk0 hkn A L

/-- Corollary 2 (`necessity` in arXiv:2612.46533):
If `n / gcd(k, n)` is even and `dim_F(ker A) > 0`, then `f_{A,L}` is not a permutation of `K`. -/
theorem not_perm_of_even_quot_and_singular
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K)
    (heven : Even (Module.finrank F K / Nat.gcd k (Module.finrank F K)))
    (hsing : 0 < Module.finrank F (LinearMap.ker A)) :
    ¬ Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) := by
  exact not_perm_of_even_quot_and_singular_proof k hk0 hkn A L heven hsing

/-- Proposition 3 (`dimension` in arXiv:2612.46533):
If `f_{A,L}` permutes `K`, then `im A + im L = K`, `dim(im A ∩ im L) = rank L - null A`,
and `dim(A⁻¹(im L)) = rank L`. -/
theorem finrank_relations_of_perm
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hperm : Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1)))) :
    LinearMap.range A ⊔ LinearMap.range L = ⊤ ∧
    Module.finrank F (LinearMap.range A ⊓ LinearMap.range L : Submodule F K) +
        Module.finrank F (LinearMap.ker A) =
      Module.finrank F (LinearMap.range L) ∧
    Module.finrank F ((LinearMap.range L).comap A) =
      Module.finrank F (LinearMap.range L) := by
  exact finrank_relations_of_perm_proof k hk0 hkn A L hperm

/-- Theorem 4 (`condition2` in arXiv:2612.46533):
`f_{A,L}` permutes `K` if and only if for every nonzero `u ∈ A⁻¹(im L)`, there exists
`δ ∈ F_{q^d}^*` with `δ u^(-e) ∈ im L' = (ker L)⊥` and `B_{A,L}(u, δ u^(-e)) ≠ Tr(δ)`. -/
theorem perm_criterion_trace_form
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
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
  exact perm_criterion_trace_form_proof k hk0 hkn A L

/-- Theorem 5 (`condition_d1` in arXiv:2612.46533):
When `gcd(k, n) = 1`, `f_{A,L}` permutes `K` if and only if `π(A⁻¹(im L)) = im L' = (ker L)⊥`
and for every nonzero `u ∈ A⁻¹(im L)`, `B_{A,L}(u, u^(-e)) ≠ 0` when `n` is even and
`B_{A,L}(u, u^(-e)) = 0` when `n` is odd. -/
theorem perm_criterion_coprime
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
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
  exact perm_criterion_coprime_proof k hk0 hkn hcop A L

/-- Theorem 6 (`rank_1` in arXiv:2612.46533):
Complete characterization when `rank L = 1`, written `L(x) = α Tr(β x)` with `α, β ≠ 0`. -/
theorem perm_rank_one_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K) (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hL : ∀ x : K, L x = α * ∑ i ∈ Finset.range (Module.finrank F K), (β * x) ^ (Fintype.card F ^ i)) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      (Module.finrank F (LinearMap.ker A) = 0 ∧
        ∃ u₀ : K, A u₀ = α ∧
          (β * u₀ ^ (Fintype.card F ^ k + 1)) ^
            (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) =
            β * u₀ ^ (Fintype.card F ^ k + 1) ∧
          (∑ i ∈ Finset.range (Module.finrank F K),
            (β * u₀ ^ (Fintype.card F ^ k + 1)) ^ (Fintype.card F ^ i)) = 0) ∨
      (∃ lam : K, lam ≠ 0 ∧
        (LinearMap.ker A : Set K) = {x : K | ∃ c : F, x = algebraMap F K c * lam} ∧
        α ∉ LinearMap.range A ∧
        (β * lam ^ (Fintype.card F ^ k + 1)) ^
          (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) =
          β * lam ^ (Fintype.card F ^ k + 1) ∧
        (∑ i ∈ Finset.range (Module.finrank F K),
          (β * lam ^ (Fintype.card F ^ k + 1)) ^ (Fintype.card F ^ i)) ≠ 0) := by
  exact perm_rank_one_iff_proof k hk0 hkn A L α β hα hβ hL

/-- Theorem 7 (`rank_2` in arXiv:2612.46533):
Complete characterization when `3 ∣ n`, `3 ∤ k`, `A = id`, `P(x) = α x + β x^q` is an
`F`-automorphism of `ker Tr_{F_{q^3}/F_q}`, and
`L(x) = λ P(Tr_3(λ^(-e) x) + Tr_3(λ^(-e) x)^(q^(2k)))`. -/
theorem perm_rank_two_trace_ker_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (h3n : 3 ∣ Module.finrank F K) (h3k : ¬ 3 ∣ k)
    (α β lam : K) (hlam : lam ≠ 0)
    (hα3 : α ^ (Fintype.card F ^ 3) = α)
    (hβ3 : β ^ (Fintype.card F ^ 3) = β)
    (hαβ : (α ^ Fintype.card F + β) ^ Fintype.card F = α ^ Fintype.card F + β)
    (hauto : α ^ 2 + α * (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2)) +
      β ^ (Fintype.card F + 1) ≠ 0) :
    Function.Bijective (fun x : K =>
      let q := Fintype.card F
      let n := Module.finrank F K
      let τ := ∑ i ∈ Finset.range (n / 3), (lam ^ (q ^ k + 1))⁻¹ ^ (q ^ (3 * i)) *
        (x ^ (q ^ k + 1)) ^ (q ^ (3 * i))
      let w := τ + τ ^ (q ^ (2 * k))
      x + lam * (α * w + β * w ^ q)) ↔
      (Even (Module.finrank F K) ∧
        (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2)) ≠ 0 ∧
        (∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F)),
          ((β ^ (Fintype.card F + 1) + (β ^ (Fintype.card F + 1)) ^ Fintype.card F +
            (β ^ (Fintype.card F + 1)) ^ (Fintype.card F ^ 2)) *
            (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2))⁻¹ ^ 2) ^ (2 ^ j)) = 1) ∨
      (Odd (Module.finrank F K) ∧ β = 0) := by
  exact perm_rank_two_trace_ker_iff_proof k hk0 hkn h3n h3k α β lam hlam hα3 hβ3 hαβ hauto

/-- Theorem 8 (`singular_rank_2` in arXiv:2612.46533):
Complete characterization when `3 ∣ n`, `A(x) = x + x^q + x^(q^2)`, and `rank L = 2`,
written `L(x) = β₁ Tr(α₁ x) + β₂ Tr(α₂ x)` with `β₁, β₂` linearly independent over `F`. -/
theorem perm_singular_rank_two_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (h3n : 3 ∣ Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hA : ∀ x : K, A x = x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2))
    (hLrank : Module.finrank F (LinearMap.range L) = 2)
    (α₁ α₂ β₁ β₂ : K)
    (hβind : LinearIndependent F ![β₁, β₂])
    (hL : ∀ x : K, L x =
      β₁ * (∑ i ∈ Finset.range (Module.finrank F K), (α₁ * x) ^ (Fintype.card F ^ i)) +
      β₂ * (∑ i ∈ Finset.range (Module.finrank F K), (α₂ * x) ^ (Fintype.card F ^ i))) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)) ∧
      IsCompl (LinearMap.range A) (LinearMap.range L) ∧
      ((¬ 3 ∣ k ∧
        ∃ lam : K,
          lam ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = lam ∧
          (∑ i ∈ Finset.range (Module.finrank F K), lam ^ (Fintype.card F ^ i)) = 1 ∧
          (Submodule.span F ({α₁, α₂} : Set K) : Set K) =
            {v : K | ∃ u : K, u + u ^ Fintype.card F + u ^ (Fintype.card F ^ 2) = 0 ∧ v = lam * u}) ∨
       (3 ∣ k ∧
        α₁ ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α₁ ∧
        α₂ ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α₂ ∧
        LinearIndependent F
          ![(1 : K),
            ∑ i ∈ Finset.range (Module.finrank F K / 3), α₁ ^ (Fintype.card F ^ (3 * i)),
            ∑ i ∈ Finset.range (Module.finrank F K / 3), α₂ ^ (Fintype.card F ^ (3 * i))])) := by
  exact perm_singular_rank_two_iff_proof k hk0 hkn h3n A L hA hLrank α₁ α₂ β₁ β₂ hβind hL

/-- Theorem 9 (`subfield_kernel` in arXiv:2612.46533):
Complete characterization when `r ∣ n`, `r > 0`, `A(x) = x + x^(q^r)`, and `rank L = r`. -/
theorem perm_subfield_kernel_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k r : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (hr0 : 0 < r) (hrn : r ∣ Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hA : ∀ x : K, A x = x + x ^ (Fintype.card F ^ r))
    (hLrank : Module.finrank F (LinearMap.range L) = r) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)) ∧
      ((¬ r ∣ k ∧
        ∃ lam : K,
          lam ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = lam ∧
          (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k r),
            lam ^ (Fintype.card F ^ (Nat.gcd k r * i))) = 1 ∧
          ∃ ell : K →ₗ[F] K,
            (∀ x : K, L x = ell (∑ i ∈ Finset.range (Module.finrank F K / r),
              (lam * x) ^ (Fintype.card F ^ (r * i)))) ∧
            (∀ x : K, x ^ (Fintype.card F ^ r) = x →
              (∑ i ∈ Finset.range (Module.finrank F K / r),
                (ell x) ^ (Fintype.card F ^ (r * i))) = 0 → x = 0)) ∨
       (r ∣ k ∧
        ∃ ell : K →ₗ[F] K,
          (∀ x : K, L x = ell (∑ i ∈ Finset.range
            (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
            x ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i)))) ∧
          (∀ x : K, x ^ (Fintype.card F ^ r) = x →
            (∑ i ∈ Finset.range (Module.finrank F K / r),
              (ell x) ^ (Fintype.card F ^ (r * i))) = 0 → x = 0))) := by
  exact perm_subfield_kernel_iff_proof k r hk0 hkn hr0 hrn A L hA hLrank

/-- Theorem 10 (`trace_constructions` in arXiv:2612.46533):
When `n / d` is odd, `d ∣ r ∣ n`, `α ∈ F_{q^d}^*`, `β ∈ K`, `A(x) = x + x^(q^k)`, and
`L(x) = α Tr_r(x) + (α + β) Tr_d(x)`, `f_{A,L}` permutes `K` iff `Tr_d(β) ≠ 0`. -/
theorem perm_trace_construction_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (k r : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (hodd : Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)))
    (hdr : Nat.gcd k (Module.finrank F K) ∣ r) (hrn : r ∣ Module.finrank F K)
    (α β : K) (hα0 : α ≠ 0)
    (hαd : α ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α) :
    Function.Bijective (fun x : K =>
      let q := Fintype.card F
      let n := Module.finrank F K
      let d := Nat.gcd k n
      x + x ^ (q ^ k) +
      α * (∑ i ∈ Finset.range (n / r), (x ^ (q ^ k + 1)) ^ (q ^ (r * i))) +
      (α + β) * (∑ i ∈ Finset.range (n / d), (x ^ (q ^ k + 1)) ^ (q ^ (d * i)))) ↔
      (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
        β ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i))) ≠ 0 := by
  exact perm_trace_construction_iff_proof k r hk0 hkn hodd hdr hrn α β hα0 hαd

/-- Theorem 11 (`subspace` in arXiv:2612.46533, answering Chase–Lisoněk 2022 Problem 3.7 for `k = 1`):
For an `r`-dimensional `F`-subspace `U` of `K`, the image `π(U)` under `u ↦ u^(-(q+1))`
(with `0 ↦ 0`) is the underlying set of an `r`-dimensional `F`-subspace of `K` if and only if
`r = 0`, or (`3 ∣ n` and `U = λ ker Tr_{F_{q^3}/F_q}`), or (`r` is an odd divisor of `n` and
`U = λ F_{q^r}`). -/
theorem pi_image_subspace_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
    (U : Submodule F K) :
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
  exact pi_image_subspace_iff_proof U

/-- Theorem 12 (`classification` in arXiv:2612.46533):
Complete classification for `k = 1` of all pairs `(A, r)` (`r > 0`) admitting a rank-`r`
`F`-linear map `L` such that `A(x) + L(x^(q+1))` permutes `K`. -/
theorem perm_k1_classification
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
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
  exact perm_k1_classification_proof hn2 A r hr hex

/-- Theorem 13 (final theorem of Section 5 in arXiv:2612.46533):
Complete explicit classification for `A(x) = x + x^q` and `k = 1`: `x + x^q + L(x^(q+1))`
permutes `K` if and only if `n` is odd and `L(x) = α Tr_r(x) + (α + β) Tr(x)` for some
positive odd divisor `r ∣ n`, `α ∈ F^*`, and `β ∈ K` with `Tr(β) ≠ 0`. -/
theorem perm_k1_artin_schreier_iff
    {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]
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
  exact perm_k1_artin_schreier_iff_proof hn2 L

end EvenCharPermPoly
