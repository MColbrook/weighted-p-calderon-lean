module

public import HalfspaceHilbertTraceKernel
public import HalfspaceHilbertZeroTrace
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! True order-ideal admissibility on the UNBOUNDED halfspace.
The actual native Hilbert trace is order preserving by the already proved
positive-height trace theorem. Its real kernel gives H10 membership from
actual absolute-base domination. Both signed positive parts then construct
an actual H10 graph with base |T| for each T in H10. No bounded-domain C1
atlas, InwardPartition, finite volume, continuous representative or supplied
trace-composition certificate is required. Adapted from the separately
reviewed native physical trace-ideal proof by Statement AI; reuse actual
halfspace trace order/kernel/positive-part proofs by Statement AI and the
pinned Apache-2.0 PDEAtlas native graph/Lp operations. New halfspace
assembly Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.Extension
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_trace_mono_of_base_mono {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hUV : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      wkpBaseCoordinateCLM U x ≤ wkpBaseCoordinateCLM V x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ trace m V y := by
  have hb : (wkpBaseCoordinateCLM (V-U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => wkpBaseCoordinateCLM V x-wkpBaseCoordinateCLM U x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hn : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM (V-U) x := by
    filter_upwards [hb,hUV] with x hx hux
    rw [hx]
    exact sub_nonneg.mpr hux
  have ht := halfspace_Hilbert_trace_nonneg_ae (V-U) hn
  have hs : (trace m (V-U) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => trace m V y-trace m U y := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [ht,hs] with y hy hsx
  rw [hsx] at hy
  exact sub_nonneg.mp hy

theorem native_halfspace_mem_H10_of_abs_base_dominated {m : ℕ}
    (W : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM V x| ≤ baseCoordCLM W x) :
    V ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)) := by
  have hW : trace m W.val=0 := halfspace_Hilbert_trace_H10_eq_zero W
  have hu : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      wkpBaseCoordinateCLM V x ≤ wkpBaseCoordinateCLM W.val x :=
    hdom.mono (fun x hx => (le_abs_self _).trans hx)
  have hneg : (wkpBaseCoordinateCLM (-W.val) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => -wkpBaseCoordinateCLM W.val x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hl : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      wkpBaseCoordinateCLM (-W.val) x ≤ wkpBaseCoordinateCLM V x := by
    filter_upwards [hneg,hdom] with x hx hd
    rw [hx]
    exact (abs_le.mp hd).1
  have hup := native_halfspace_trace_mono_of_base_mono V W.val hu
  have hlo := native_halfspace_trace_mono_of_base_mono (-W.val) V hl
  have hw : (trace m W.val : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume] fun _ => 0 := by
    rw [hW]
    exact Lp.coeFn_zero _ _ _
  have hN : (trace m (-W.val) : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume] fun _ => 0 := by
    rw [map_neg,hW,neg_zero]
    exact Lp.coeFn_zero _ _ _
  apply (halfspace_Hilbert_trace_eq_zero_iff_mem_H10 V).mp
  apply Lp.ext
  filter_upwards [hup,hlo,hw,hN,Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))]
    with y hy hlx hwx hnx hz
  rw [hwx] at hy
  rw [hnx] at hlx
  rw [hz]
  exact le_antisymm hy hlx

theorem exists_native_halfspace_H10_absolute_base {m : ℕ}
    (T : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) :
    ∃ W : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (baseCoordCLM W : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x => |baseCoordCLM T x| := by
  have ht : trace m T.val=0 := halfspace_Hilbert_trace_H10_eq_zero T
  have hp : halfspacePositivePart T.val ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)) := by
    apply (halfspacePositivePart_mem_H10_iff_trace_nonpos T.val).mpr
    rw [ht]
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))).mono (fun y hy => hy.le)
  have hn : halfspacePositivePart (-T.val) ∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)) := by
    apply (halfspacePositivePart_mem_H10_iff_trace_nonpos (-T.val)).mpr
    rw [map_neg,ht,neg_zero]
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))).mono (fun y hy => hy.le)
  let P : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) := ⟨halfspacePositivePart T.val,hp⟩
  let N : H10SpaceOn (m+1) (HalfSpace.upper (m+1)) := ⟨halfspacePositivePart (-T.val),hn⟩
  refine ⟨P+N,?_⟩
  rw [map_add]
  have htneg : (wkpBaseCoordinateCLM (-T.val) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] fun x => -baseCoordCLM T x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [Lp.coeFn_add (baseCoordCLM P) (baseCoordCLM N),
    halfspacePositivePart_base_ae T.val,halfspacePositivePart_base_ae (-T.val),htneg]
      with x hx hpv hnv htv
  change (baseCoordCLM P+baseCoordCLM N) x=baseCoordCLM P x+baseCoordCLM N x at hx
  change baseCoordCLM P x=max (baseCoordCLM T x) 0 at hpv
  change baseCoordCLM N x=max (wkpBaseCoordinateCLM (-T.val) x) 0 at hnv
  rw [hx,hpv,hnv,htv]
  by_cases hs : 0 ≤ baseCoordCLM T x
  · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),add_zero,abs_of_nonneg hs]
  · have hs' := le_of_lt (lt_of_not_ge hs)
    rw [max_eq_right hs',max_eq_left (neg_nonneg.mpr hs'),zero_add,abs_of_nonpos hs']

end WeightedCalderon.CriticalRegularity
