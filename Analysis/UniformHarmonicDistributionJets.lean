module

public import UniformHarmonicDistributionH1
public import MatrixStateJetBounds

/-! DERIVED all-order local jets of every genuine smooth reading of a harmonic
native distribution, uniformly in its actual finite-order bound M. Real Riesz/H1
norm and true interior elliptic estimates prove C BEFORE every T/M/reading/point.
No desired point-evaluation/jet-continuity certificate. AI author Codex
Codex AI; actual previously attributed H1/elliptic/Morrey tools reused. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology NNReal
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem exists_harmonic_distribution_local_jet_uniform_finite_order_bound
    (Ω O : Opens E) (hOΩ : O ≤ Ω)
    (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (K : Compacts E) (hOK : (O : Set E) ⊆ (K : Set E))
    (V : Set E) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVΩ : closure V ⊆ (Ω : Set E))
    (U : Set E) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hKU : Disjoint (K : Set E) U)
    (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => a i j x))
    (L : Compacts E) (hLU : (L : Set E) ⊆ U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ V)
    (W : Set E) (hW : IsOpen W) (hOW : (O : Set E) ⊆ W)
    (hχW : ∀ x ∈ W, χ =ᶠ[nhds x] fun _ => (1 : ℝ))
    (hAnnulus : tsupport χ \ W ⊆ (L : Set E))
    (r k : ℕ) (P : Set E) (hPc : IsCompact P) (hPO : P ⊆ (O : Set E))
    (hposO : ∀ x ∈ (O : Set E), Matrix.PosDef (fun i j => a i j x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : 𝓓'(Ω,ℝ)) (M : ℝ), 0 ≤ M →
      nativeFiniteOrderBound Ω L (hLU.trans ((subset_closure.trans hUV).trans
        (subset_closure.trans hVΩ))) r T M →
      (∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) = 0) →
      ∀ (v : E → ℝ), ContDiffOn ℝ ∞ v (O : Set E) →
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ →
      ∀ x ∈ P, ‖iteratedFDeriv ℝ k v x‖ ≤ M*C := by
  obtain ⟨C₀,hC₀,hH1⟩ :=
    exists_harmonic_distribution_local_native_H1_uniform_finite_order_bound
      Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
      U hU hUc hUV hKU hpos L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus r
  let AO := fun i j => restrictDerivLp hOΩ (A i j)
  have hAO : ∀ i j, (AO i j : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n (O : Set E)] a i j :=
    fun i j => (restrictDerivLp_apply_ae hOΩ (A i j)).trans
      (ae_mono (domainMeasure_le hOΩ) (hArep i j))
  obtain ⟨B,hB,hjet⟩ := exists_matrix_restrictedState_jet_bound O hn (O : Set E)
    O.isOpen (Subset.refl _) AO a (fun i j => (ha i j).contDiffOn)
    hAO hposO P hPc hPO k
  refine ⟨C₀*B,mul_nonneg hC₀ hB,?_⟩
  intro T M hM hfinite hH v hv hrepv x hx
  obtain ⟨u,hu,hrep,hweak⟩ := hH1 T M hM hfinite hH
  have hbaseLI : LocallyIntegrableOn (wkpBaseCoordinateCLM u : E → ℝ) (O : Set E)
      (volume.restrict (O : Set E)) :=
    ((Lp.memLp (wkpBaseCoordinateCLM u)).locallyIntegrable (by norm_num)).locallyIntegrableOn O
  have hvLI : LocallyIntegrableOn v (O : Set E) (volume.restrict (O : Set E)) :=
    hv.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hae := Distribution.ofFun_injective hvLI hbaseLI (hrepv.symm.trans hrep)
  have hvae : v =ᵐ[SobolevSpace.domainMeasure n (O : Set E)] (wkpBaseCoordinateCLM u : E → ℝ) := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet,inter_self] using hae
  have hweak' : IsInteriorWeakDivergenceSolution AO 0
      (restrictCLM O.isOpen.measurableSet (Subset.refl (O : Set E)) u) := by
    simpa only [restrictCLM_self,ContinuousLinearMap.id_apply,AO] using hweak
  calc
    _ ≤ B*‖u‖ := hjet u v hv hvae hweak' x hx
    _ ≤ B*(M*C₀) := mul_le_mul_of_nonneg_left hu hB
    _ = M*(C₀*B) := by ring

end WeightedCalderon.DistributionRegularity
end
