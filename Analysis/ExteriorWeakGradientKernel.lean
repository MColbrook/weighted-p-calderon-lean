module
public import SupportedExteriorSobolev
public import NormalExteriorComponentEscape
public import PDE.Spaces.Sobolev.Inequalities.Poincare.Mean.ZeroGradient
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! Genuine zero-gradient kernel for the supported physical exterior H1 space.
Zero weak gradient gives actual AE constants on open components. A real open
zero ball forces each relevant constant to zero; a countable open subcover
combines the AE conclusions. The actual normal-strip theorem DERIVES those
balls by continuing the SAME fibre, and derives boundedness/openness itself.
No Poincare, kernel-injectivity or accessibility certificate supports that final
normal-strip root. Codex AI; PDEAtlas zero-gradient
theorem and pinned Mathlib Lindelof/measure proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Metric MeasureTheory
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem ae_eq_zero_of_weak_gradient_zero_of_component_zero_balls
    (A O : Set (ℝ^n)) (hA : IsOpen A) (hO : MeasurableSet O) (hOA : O⊆A)
    (f : ℝ^n → ℝ) (hf : IntegrableOn f A)
    (hweak : ∀ i,HasWeakDerivativeOn A [i] f 0)
    (hsupp : f =ᵐ[volume.restrict (A \ O)] (fun _ => 0))
    (hEscape : ∀ x∈O,∃ y : ℝ^n,∃ ε : ℝ,0<ε ∧
      ball y ε⊆connectedComponentIn A x \ O) :
    f =ᵐ[volume.restrict A] (fun _ => 0) := by
  have hComp (x : ℝ^n) (hx : x∈O) :
      f =ᵐ[volume.restrict (connectedComponentIn A x)] (fun _ => 0) := by
    let C : Set (ℝ^n) := connectedComponentIn A x
    have hC : IsOpen C := hA.connectedComponentIn
    have hConn : IsConnected C := isConnected_connectedComponentIn_iff.mpr (hOA hx)
    have hCA : C⊆A := connectedComponentIn_subset A x
    obtain ⟨c,hconst⟩ := exists_ae_eq_const_of_weak_gradient_zero hC hConn
      (hf.mono_set hCA) (fun i => HasWeakDerivativeOn.mono hC.measurableSet hCA (hweak i))
    obtain ⟨y,ε,hε,hBall⟩ := hEscape x hx
    have hBallC : ball y ε⊆C := fun z hz => (hBall hz).1
    have hBallOut : ball y ε⊆A \ O :=
      fun z hz => ⟨hCA (hBall hz).1,(hBall hz).2⟩
    have hconstB := ae_restrict_of_ae_restrict_of_subset hBallC hconst
    have hzeroB := ae_restrict_of_ae_restrict_of_subset hBallOut hsupp
    have hBallPos : 0<volume (ball y ε) :=
      isOpen_ball.measure_pos volume ⟨y,mem_ball_self hε⟩
    have hcAE : ∀ᵐ z ∂volume.restrict (ball y ε),c=0 :=
      Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hconstB) hzeroB
    obtain ⟨z,_hz,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBallPos.ne' hcAE
    rw [hc] at hconst
    exact hconst
  let U : O → Set (ℝ^n) := fun x => connectedComponentIn A x
  have hCover : O⊆⋃ x : O,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_connectedComponentIn (hOA hx)⟩
  obtain ⟨S,hS,hSCover⟩ :=
    (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover U
      (fun _ => hA.connectedComponentIn) hCover
  have hUnion : ∀ᵐ x ∂volume.restrict (⋃ i∈S,U i),f x=0 :=
    (ae_restrict_biUnion_iff U hS (fun x => f x=0)).mpr
      (fun i _hi => hComp i i.property)
  have hOzero := ae_restrict_of_ae_restrict_of_subset hSCover hUnion
  have hOn := (ae_restrict_iff' hO).mp hOzero
  have hOff := (ae_restrict_iff' (hA.measurableSet.diff hO)).mp hsupp
  apply (ae_restrict_iff' hA.measurableSet).mpr
  filter_upwards [hOn,hOff] with x hxOn hxOff
  intro hxA
  by_cases hxO : x∈O
  · exact hxOn hxO
  · exact hxOff ⟨hxA,hxO⟩

theorem supportedH1_gradient_kernel_of_component_zero_balls
    (A O : Set (ℝ^n)) (hA : IsOpen A) (hBound : Bornology.IsBounded A)
    (hO : MeasurableSet O) (hOA : O⊆A)
    (hEscape : ∀ x∈O,∃ y : ℝ^n,∃ ε : ℝ,0<ε ∧
      ball y ε⊆connectedComponentIn A x \ O)
    (u : supportedH1 A O)
    (hGrad : wkpGradientCLM (u : HkSpaceOn n 1 A)=0) : u=0 := by
  have hFinite : volume A<∞ := hBound.measure_lt_top
  letI : IsFiniteMeasure (domainMeasure n A) := ⟨by simpa [domainMeasure] using hFinite⟩
  have hf : IntegrableOn (baseRepresentative (u : HkSpaceOn n 1 A)) A := by
    exact MemLp.integrable (by norm_num : 1≤(2 : ℝ≥0∞))
      (Lp.memLp (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) (baseIndex n 1)))
  have hCoord (i : Fin n) :
      (((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A) (singleDerivIndex n i))=0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · calc
        _ ≤ ‖wkpGradientCLM (u : HkSpaceOn n 1 A)‖ :=
          norm_derivCoordinate_le_wkpGradientCLM _ i
        _ = 0 := by rw [hGrad,norm_zero]
    · exact norm_nonneg _
  have hweak (i : Fin n) :
      HasWeakDerivativeOn A [i] (baseRepresentative (u : HkSpaceOn n 1 A)) 0 := by
    have h := (u : HkSpaceOn n 1 A).property (singleDerivIndex n i)
    have hzero : ((((u : HkSpaceOn n 1 A) : WkpAmbientOn n 1 2 A)
        (singleDerivIndex n i)) : ℝ^n → ℝ) =ᵐ[domainMeasure n A] (0 : ℝ^n → ℝ) := by
      rw [hCoord i]
      exact Lp.coeFn_zero ℝ 2 (domainMeasure n A)
    simpa only [singleDerivIndex_toList,baseRepresentative] using h.congr_ae Filter.EventuallyEq.rfl hzero
  have hSupp := (mem_supportedH1_iff_coordinates_ae_zero A O
    (u : HkSpaceOn n 1 A)).mp u.property (baseIndex n 1)
  have hzero := ae_eq_zero_of_weak_gradient_zero_of_component_zero_balls
    A O hA hO hOA (baseRepresentative (u : HkSpaceOn n 1 A)) hf hweak hSupp hEscape
  have hBase : wkpBaseCoordinateCLM (u : HkSpaceOn n 1 A)=0 := by
    apply Lp.ext
    simpa only [wkpBaseCoordinateCLM_apply,baseRepresentative,domainMeasure] using
      hzero.trans (Lp.coeFn_zero ℝ 2 (domainMeasure n A)).symm
  apply Subtype.ext
  change (u : HkSpaceOn n 1 A)=(0 : HkSpaceOn n 1 A)
  apply wkpBaseCoordinateCLM_injective hA
  rw [map_zero]
  exact hBase

theorem supported_normal_exterior_gradient_kernel
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (E : Q × ℝ → (ℝ^n)) (δ : ℝ) (hδ : 0<δ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : ℝ^n)=E (q : Q × ℝ)) :
    let A := E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0)
    let O := E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)
    ∀ u : supportedH1 A O,wkpGradientCLM (u : HkSpaceOn n 1 A)=0 → u=0 := by
  let A : Set (ℝ^n) := E '' ((univ : Set Q) ×ˢ Ioo (-7*δ/8) 0)
  let O : Set (ℝ^n) := E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) 0)
  have hSub (c : ℝ) (hc : -δ≤c) : Ioo c 0⊆Ioo (-δ) δ := by
    intro t ht
    exact ⟨lt_of_le_of_lt hc ht.1,lt_trans ht.2 hδ⟩
  have hA : IsOpen A := normal_time_image_isOpen E δ hV H hH (-7*δ/8) 0
    (hSub _ (by linarith))
  have hO : IsOpen O := normal_time_image_isOpen E δ hV H hH (-δ/2) 0
    (hSub _ (by linarith))
  have hCompact := normal_closed_time_image_isCompact E δ H hH (-7*δ/8) 0
    (by linarith) hδ
  have hBound : Bornology.IsBounded A := hCompact.isBounded.subset (image_mono (by
    intro q hq
    exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩))
  have hOA : O⊆A := image_mono (by
    intro q hq
    exact ⟨mem_univ _,by linarith [hq.2.1],hq.2.2⟩)
  have hEscape : ∀ x∈O,∃ y : ℝ^n,∃ ε : ℝ,0<ε ∧
      ball y ε⊆connectedComponentIn A x \ O := by
    rintro x ⟨q,hq,rfl⟩
    obtain ⟨_ho,_hc,_hx,_hsub,ε,hε,hBall⟩ :=
      normal_exterior_component_has_open_zero_region E δ hδ hV H hH q hq
    refine ⟨E (q.1,-3*δ/4),ε,hε,?_⟩
    intro z hz
    exact ⟨(hBall hz).1,fun hzo => (hBall hz).2 (subset_closure hzo)⟩
  change ∀ u : supportedH1 A O,wkpGradientCLM (u : HkSpaceOn n 1 A)=0 → u=0
  intro u hu
  exact supportedH1_gradient_kernel_of_component_zero_balls
    A O hA hBound hO.measurableSet hOA hEscape u hu

end WeightedCalderon.PhysicalExterior
