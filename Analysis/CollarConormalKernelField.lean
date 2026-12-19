module
public import CollarKernelWordJets
public import BoundaryNormalSmooth
public import OriginalBoundaryNormal

/-! A genuinely smooth physical-boundary conormal kernel FIELD formed
from the proved mixed derivative words of one coherent-image kernel.
Normals are the actual chart-derived outward unit normals, identified
with the intrinsic atlas normal on the true physical frontier. Every
smoothness assertion is within the physical closure/chart window.
This constructs the candidate mixed conormal field; its identification
with the physical DN difference still requires the variational and
Gauss--Green identities and is NOT asserted here.
New proof assembly: Codex AI, reusing attributed
actual chart-normal and Morrey/Riesz foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "Y" => DerivLp (m+1) 2 Ω

 def actualChartTensorConormalComponent
    (G : CalderonN.MetricField (m+1))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (k j : Fin (m+1)) (x : Space (m+1)) : ℝ :=
  ∑ i : Fin (m+1),actualChartOutwardUnitNormal e k x i*G x i j

 theorem actualChartTensorConormalComponent_contDiffOn
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (k j : Fin (m+1)) :
    ContDiffOn ℝ ∞ (actualChartTensorConormalComponent G e k j) e.source := by
  apply ContDiffOn.sum
  intro i hi
  have hn := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    (contDiffOn_actualChartOutwardUnitNormal e he hei k)
  exact hn.mul ((hG.1 i j).mono (subset_univ _))

 theorem actualChartTensorConormalComponent_eq_intrinsic
    (G : CalderonN.MetricField (m+1))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (k j : Fin (m+1))
    (hside : ∀ x ∈ e.source,x ∈ Ω ↔ 0 < e x k)
    (x : Space (m+1)) (hxe : x ∈ e.source) (hxb : x ∈ frontier Ω) :
    actualChartTensorConormalComponent G e k j x =
      ∑ i : Fin (m+1),SobolevSpace.Trace.C1.outwardUnitNormal (Ω := Ω) ⟨x,hxb⟩ i*G x i j := by
  unfold actualChartTensorConormalComponent
  rw [actualChartOutwardUnitNormal_eq_intrinsic e he hei k hside x hxe hxb]

 def coherentImageConormalKernel
    (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (G : CalderonN.MetricField (m+1))
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (k l : Fin (m+1)) (z : Space (m+1) × Space (m+1)) : ℝ :=
  -(∑ i : Fin (m+1),∑ j : Fin (m+1),
    actualChartTensorConormalComponent G e k i z.1 *
      actualChartTensorConormalComponent G f l j z.2 *
        coherentImageKernelWord L A [i] [j] z)

 theorem coherentImageConormalKernel_contDiffOn
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm)
    (k l : Fin (m+1)) :
    ContDiffOn ℝ ∞ (coherentImageConormalKernel L A G e f k l)
      ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source)) := by
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i hi
  apply ContDiffOn.sum
  intro j hj
  have hx : ContDiffOn ℝ ∞
      (fun z : Space (m+1) × Space (m+1) => actualChartTensorConormalComponent G e k i z.1)
      ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source)) :=
    (actualChartTensorConormalComponent_contDiffOn G hG e he hei k i).comp
      contDiffOn_fst (fun z hz => hz.1.2)
  have hy : ContDiffOn ℝ ∞
      (fun z : Space (m+1) × Space (m+1) => actualChartTensorConormalComponent G f l j z.2)
      ((closure Ω ∩ e.source) ×ˢ (closure Ω ∩ f.source)) :=
    (actualChartTensorConormalComponent_contDiffOn G hG f hf hfi l j).comp
      contDiffOn_snd (fun z hz => hz.2.2)
  exact (hx.mul hy).mul ((coherentImageKernelWord_contDiffOn_closure hΩ L A hA [i] [j]).mono
    (fun z hz => ⟨hz.1.1,hz.2.1⟩))

 theorem coherentImageConormalKernel_transpose
    (L : Y →L[ℝ] Y) (hL : ∀ F H : Y,⟪L F,H⟫_ℝ = ⟪F,L H⟫_ℝ)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (G : CalderonN.MetricField (m+1))
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (k l : Fin (m+1)) (x y : Space (m+1)) :
    coherentImageConormalKernel L A G e f k l (x,y) =
      coherentImageConormalKernel L A G f e l k (y,x) := by
  unfold coherentImageConormalKernel
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [coherentImageKernelWord_transpose L hL A [i] [j] x y]
  ring

end WeightedCalderon.GreenSource
