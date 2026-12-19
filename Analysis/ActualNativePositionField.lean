module
public import SourceExtension
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Components
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative
/-! The true position map is a native H1 vector field on a neighborhood of
any compact set, including on domains of infinite measure. A genuine smooth
compact scalar cutoff constructs every component, and actual derivative rows
are the Euclidean coordinate vectors on the same OPEN neighborhood.
No native identity field or derivative certificate is supplied. PDEAtlas and
Mathlib cutoff/graph calculus reused; Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem exists_actual_native_position_field_near_compact {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K O : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (X : W^{1,2}(Ω; EuclideanSpace ℝ (Fin n))),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ O ∧
      (∀ᵐ x ∂domainMeasure n Ω,x ∈ V → X.val (baseIndex n 1) x = x) ∧
      ∀ᵐ x ∂domainMeasure n Ω,x ∈ V → ∀ k : Fin n,
        X.val (singleDerivIndex n k) x = EuclideanSpace.single k 1 := by
  obtain ⟨χ,V,hχ,hχc,_,hV,hKV,hVO,hOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact K O hK hO hKO
  let f (i : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ x*x i
  have hf (i : Fin n) : ContDiff ℝ ∞ (f i) :=
    hχ.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  have hfc (i : Fin n) : HasCompactSupport (f i) := hχc.mul_right
  let Z (i : Fin n) : WkpSpaceOn n 1 2 (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    mkWkpSpaceOnOfContDiff (f i) (hf i) (hfc i)
  let X := VectorValued.ofComponentsCLM (Ω := Ω) Z
  have hBase : ∀ᵐ x ∂domainMeasure n Ω,∀ i : Fin n,(Z i).val (baseIndex n 1) x = f i x := by
    exact ae_all_iff.mpr fun i => by
      simpa only [Z,baseIndex_toList,PDE.iteratedPartialDeriv] using!
        mkWkpSpaceOnOfContDiff_apply_ae (Ω := (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (f i) (hf i) (hfc i) (baseIndex n 1)
  have hFirst : ∀ᵐ x ∂domainMeasure n Ω,∀ i k : Fin n,
      (Z i).val (singleDerivIndex n k) x = PDE.partialDeriv k (f i) x := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => by
      simpa only [Z,singleDerivIndex_toList,PDE.iteratedPartialDeriv] using!
        mkWkpSpaceOnOfContDiff_apply_ae (Ω := (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (f i) (hf i) (hfc i) (singleDerivIndex n k)
  have hDerivative (i k : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ V) :
      PDE.partialDeriv k (f i) x = (EuclideanSpace.single k (1 : ℝ)) i := by
    have hGerm : f i =ᶠ[𝓝 x] (fun y => y i) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      change χ y*y i = y i
      rw [hOne hy,one_mul]
    change fderiv ℝ (f i) x (EuclideanSpace.single k 1) = _
    rw [hGerm.fderiv_eq]
    change fderiv ℝ (EuclideanSpace.proj i) x (EuclideanSpace.single k 1) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  refine ⟨V,X,hV,hKV,hVO,?_,?_⟩
  · filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae (Ω := Ω) Z (baseIndex n 1),hBase]
      with x hx hb
    intro hmem
    rw [hx]
    apply PiLp.ext
    intro i
    change (Z i).val (baseIndex n 1) x = x i
    rw [hb i]
    change χ x*x i = x i
    rw [hOne hmem,one_mul]
  · have hX := ae_all_iff.mpr fun k =>
      VectorValued.ofComponentsCLM_coordinate_ae (Ω := Ω) Z (singleDerivIndex n k)
    filter_upwards [hX,hFirst] with x hx hd
    intro hmem k
    rw [hx k]
    apply PiLp.ext
    intro i
    change (Z i).val (singleDerivIndex n k) x = (EuclideanSpace.single k (1 : ℝ)) i
    rw [hd i k,hDerivative i k x hmem]

end WeightedCalderon.CriticalRegularity
