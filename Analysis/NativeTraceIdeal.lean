module
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Lattice
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! True order-ideal admissibility in the native physical H10 space.
The actual C1 trace lattice identity proves positivity and order from AE
bounds on genuine H1 bases, without any continuous scalar representative.
The real trace kernel then shows that an H1 field dominated in absolute
value by a genuine H10 field belongs to H10. This supplies admissibility
for actual bounded Sobolev tests dominated by sums of genuine component
tails; it does not assert such source domination or boundary regularity.
Reuse: PDEAtlas Team Apache-2.0 actual positive-part trace/kernel/density
proofs at immutable 5667695a5658fd715b2b0066e961f33fe056b258, and Mathlib
actual Lp representatives/order. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Boundary SobolevSpace.Approximation.UpToBoundary
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

 theorem nativeC1_trace_nonneg_of_base_nonneg {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (U : WkpSpaceOn (m+1) 1 2 Ω)
    (hU : ∀ᵐ x ∂domainMeasure (m+1) Ω,0 ≤ baseRepresentative U x) :
    ∀ᵐ x ∂surfaceMeasure Ω,0 ≤ SobolevSpace.Trace.C1.trace U x := by
  have heq : lipschitzCompositionOn hΩ.isOpen Lp.lipschitzWith_pos_part U = U := by
    apply WkpSpaceOn.ext_of_base_ae hΩ.isOpen
    filter_upwards [lipschitzCompositionOn_base_ae hΩ.isOpen Lp.lipschitzWith_pos_part U,hU]
      with x hx hux
    exact hx.trans (max_eq_left hux)
  have ht := SobolevSpace.Trace.C1.trace_posPart P U
  rw [heq] at ht
  filter_upwards [Lp.coeFn_posPart (SobolevSpace.Trace.C1.trace U)] with x hx
  have he : SobolevSpace.Trace.C1.trace U x = Lp.posPart (SobolevSpace.Trace.C1.trace U) x :=
    congrArg (fun t : Lp ℝ 2 (surfaceMeasure Ω) => t x) ht
  rw [he,hx]
  exact le_max_right _ _

 theorem nativeC1_trace_mono_of_base_mono {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (U V : WkpSpaceOn (m+1) 1 2 Ω)
    (hUV : ∀ᵐ x ∂domainMeasure (m+1) Ω,baseRepresentative U x ≤ baseRepresentative V x) :
    ∀ᵐ x ∂surfaceMeasure Ω,SobolevSpace.Trace.C1.trace U x ≤ SobolevSpace.Trace.C1.trace V x := by
  have hb : (baseRepresentative (V-U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] fun x => baseRepresentative V x-baseRepresentative U x := by
    change (wkpBaseCoordinateCLM (V-U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[_] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hn : ∀ᵐ x ∂domainMeasure (m+1) Ω,0 ≤ baseRepresentative (V-U) x := by
    filter_upwards [hb,hUV] with x hx hux
    rw [hx]
    exact sub_nonneg.mpr hux
  have ht := nativeC1_trace_nonneg_of_base_nonneg P (V-U) hn
  have hs : (SobolevSpace.Trace.C1.trace (V-U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[surfaceMeasure Ω] fun x => SobolevSpace.Trace.C1.trace V x-SobolevSpace.Trace.C1.trace U x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [ht,hs] with x hx hsx
  rw [hsx] at hx
  exact sub_nonneg.mp hx

 theorem nativeC1_mem_H10_of_abs_base_dominated {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} [hΩ : C1ExtensionAtlas (m+1) Ω]
    (P : InwardPartition Ω) (W : H10SpaceOn (m+1) Ω) (V : WkpSpaceOn (m+1) 1 2 Ω)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) Ω,|baseRepresentative V x| ≤ baseRepresentative W.val x) :
    V ∈ (h10SubmoduleOn (n := m+1) (Ω := Ω)).toSubmodule := by
  have hW : SobolevSpace.Trace.C1.trace W.val = 0 :=
    (SobolevSpace.Trace.C1.trace_eq_zero_iff_mem_H10 W.val).mpr W.property
  have hupper : ∀ᵐ x ∂domainMeasure (m+1) Ω,baseRepresentative V x ≤ baseRepresentative W.val x :=
    hdom.mono (fun x hx => (le_abs_self _).trans hx)
  have hneg : (baseRepresentative (-W.val) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] fun x => -baseRepresentative W.val x := by
    change (wkpBaseCoordinateCLM (-W.val) : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[_] _
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hlower : ∀ᵐ x ∂domainMeasure (m+1) Ω,baseRepresentative (-W.val) x ≤ baseRepresentative V x := by
    filter_upwards [hneg,hdom] with x hx hd
    rw [hx]
    exact (abs_le.mp hd).1
  have hup := nativeC1_trace_mono_of_base_mono P V W.val hupper
  have hlo := nativeC1_trace_mono_of_base_mono P (-W.val) V hlower
  have hWae : (SobolevSpace.Trace.C1.trace W.val : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[surfaceMeasure Ω] fun _ => 0 := by
    rw [hW]
    exact Lp.coeFn_zero _ _ _
  have hNae : (SobolevSpace.Trace.C1.trace (-W.val) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[surfaceMeasure Ω] fun _ => 0 := by
    rw [map_neg,hW,neg_zero]
    exact Lp.coeFn_zero _ _ _
  have hVae : (SobolevSpace.Trace.C1.trace V : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[surfaceMeasure Ω] fun _ => 0 := by
    filter_upwards [hup,hlo,hWae,hNae] with x hu hl hw hn
    rw [hw] at hu
    rw [hn] at hl
    exact le_antisymm hu hl
  exact (SobolevSpace.Trace.C1.trace_eq_zero_iff_mem_H10 V).mp (Lp.eq_zero_iff_ae_eq_zero.mpr hVae)

end WeightedCalderon.Extension
