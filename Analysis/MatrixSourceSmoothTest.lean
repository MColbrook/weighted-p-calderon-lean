module

public import MatrixSourceSmoothAway
public import NativeZeroLowerOrder
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors

/-! Genuine smooth-test source solutions, INCLUDING the forcing support.
Every Sobolev forcing order is constructed from the same actual global smooth
compact test. The actual matrix inverse equation and real interior regularity
then produce one coherent infinity representative on the chosen interior set.
AI-author Codex AI; reuses PDEAtlas constructors, interior
elliptic regularity and Morrey/coherence (pinned Apache-2.0), and the actual
matrix source operator of Codex AI. No smooth-reading certificate. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 def nativeCompactTestSource (Ω : Set E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : DerivLp n 2 Ω :=
  wkpBaseCoordinateCLM
    (globalTestFunctionToWkpOn (n := n) (k := 0) (p := 2) (Ω := Ω) φ)

 theorem native_globalTest_base_ae (Ω : Set E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (q : ℕ) :
    (wkpBaseCoordinateCLM
      (globalTestFunctionToWkpOn (n := n) (k := q) (p := 2) (Ω := Ω) φ) : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] φ := by
  simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv,TestFunction.toFun_eq_coe] using
    (globalTestFunctionToWkpOn_coordinate_ae
      (n := n) (k := q) (p := 2) (Ω := Ω) φ (baseIndex n q))

 theorem nativeCompactTestSource_ae (Ω : Set E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (nativeCompactTestSource Ω φ : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n Ω] φ :=
  native_globalTest_base_ae Ω φ 0

 theorem matrixSource_exists_smooth_test
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (Ω : Set E))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f V ∧
      f =ᵐ[SobolevSpace.domainMeasure n V]
        (wkpBaseCoordinateCLM
          ((matrixDirichletSource hn hΩb A hA
            (nativeCompactTestSource (Ω : Set E) φ)).val) : E → ℝ) := by
  letI : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
  apply MeasureTheory.exists_contDiffOn_ae_eq_of_forall_nat (μ := volume)
    hV (subset_refl V) subset_closure
  intro k
  let q := k+n+2
  let Fq := globalTestFunctionToWkpOn
    (n := n) (k := q) (p := 2) (Ω := (Ω : Set E)) φ
  have hFq : wkpBaseCoordinateCLM Fq =
      nativeCompactTestSource (Ω : Set E) φ := by
    apply Lp.ext
    exact (native_globalTest_base_ae (Ω : Set E) φ q).trans
      (nativeCompactTestSource_ae (Ω : Set E) φ).symm
  let u := (matrixDirichletSource hn hΩb A hA
    (nativeCompactTestSource (Ω : Set E) φ)).val
  have hfull : IsInteriorWeakFullDivergenceSolution A 0 0
      (wkpBaseCoordinateCLM Fq) u := by
    apply (native_full_zero_iff_principal (Ω : Set E) A _ u).2
    rw [hFq]
    exact matrixDirichletSource_interiorWeak Ω hn hΩb A hA _
  obtain ⟨W,hW⟩ := exists_interior_higherOrder_of_contDiffOn q Ω.isOpen
    A 0 0 a 0 0
    (fun i j => (ha i j).of_le (by simp))
    (fun i => contDiffOn_const) contDiffOn_const hArep
    (fun i => Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
    (Lp.coeFn_zero ℝ ∞ (SobolevSpace.domainMeasure n (Ω : Set E)))
    hA Fq u hfull hV hVc hVΩ
  have hm : k+1+n/2 ≤ q+2 := by
    have hdiv : n/2 ≤ n := Nat.div_le_self n 2
    dsimp only [q]
    omega
  obtain ⟨f,hf,hrep⟩ :=
    SobolevSpace.GraphSpace.exists_contDiffAt_representative_of_order hn hV W hm
  refine ⟨f,(fun x hx => (hf x hx).contDiffWithinAt),?_⟩
  filter_upwards [hrep,
    restrictDerivLp_apply_ae (subset_closure.trans hVΩ)
      (wkpBaseCoordinateCLM u)] with x hx hres
  have hv := congrArg (fun z : DerivLp n 2 V => z x) hW
  exact hx.trans (hv.trans hres)


end WeightedCalderon.DistributionRegularity
end
