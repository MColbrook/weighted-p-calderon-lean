module

public import GeometricDirichlet

/-!
# A genuine Banach space of physical fractional boundary data at every p>1

Boundary data consist of a physical surface Lp value and compatible localized
Gagliardo coordinates of order 1-1/p. Compatibility is a closed kernel in an
actual finite Lp product. This definition refers only to boundary functions,
surface measure, chart maps, and Gagliardo difference integrals; it does not
define the boundary space as the range of an interior trace.

The construction and the injectivity proof adapt the p=2 boundary graph in
PDEAtlas's `Boundary/Trace/C1/Fractional/Space.lean`, Apache-2.0, PDEAtlas Team,
commit `5667695a5658fd715b2b0066e961f33fe056b258`. Here the coordinate spaces
are the already proved actual Gagliardo spaces at all real p>1. The actual
bounded lifting is reused from the kernel-checked finite-exponent trace theorem.
Author of the generalization: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryFractional

open MeasureTheory Set Filter
open scoped ENNReal Topology Sobolev
open SobolevSpace.Fractional SobolevSpace.Boundary.Geometry.SurfaceMeasure

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rpow_one_div_cancel {a q : ℝ} (ha : 0 ≤ a) (hq : q ≠ 0) :
    (a ^ (1 / q)) ^ q = a := by
  simpa only [one_div] using Real.rpow_inv_rpow ha hq

/-- Actual order 1-1/p Gagliardo data in one Euclidean parameter chart. -/
abbrev LocalSpace (m : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  GagliardoSpace m (1 - 1 / p) univ (p := ENNReal.ofReal p)

/-- Underlying actual chart Lp value; restriction to the whole space is removed. -/
theorem univMeasureIdentity (m : ℕ) :
    MeasurePreserving (id : Euclidean m → Euclidean m)
      (volume : Measure (Euclidean m)) ((volume : Measure (Euclidean m)).restrict univ) :=
  ⟨measurable_id, by simp only [Measure.map_id, Measure.restrict_univ]⟩

/-- The actual Lp identity induced by that proved measure-preserving map. -/
def localValue (m : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    LocalSpace m p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume : Measure (Euclidean m)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (univMeasureIdentity m)).toContinuousLinearMap.comp
    (GagliardoSpace.toLp m (1 - 1 / p) univ (p := ENNReal.ofReal p) (F := ℝ))

theorem localValue_injective (m : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Function.Injective (localValue m p) := by
  intro u v huv
  apply GagliardoSpace.toLp_injective
  exact (Lp.compMeasurePreservingₗᵢ ℝ id (univMeasureIdentity m)).injective huv

theorem localValue_coe_ae (m : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (v : LocalSpace m p) :
    (localValue m p v : Euclidean m → ℝ) =ᵐ[volume]
      (GagliardoSpace.toLp m (1 - 1 / p) univ v : Euclidean m → ℝ) := by
  change Lp.compMeasurePreserving id (univMeasureIdentity m)
    (GagliardoSpace.toLp m (1 - 1 / p) univ v) =ᵐ[volume] _
  simpa only [Function.comp_def, id_eq] using
    Lp.coeFn_compMeasurePreserving (GagliardoSpace.toLp m (1 - 1 / p) univ v)
      (univMeasureIdentity m)

/-- Underlying chart Lp values are exactly the actual Gagliardo functions. -/
theorem mem_range_localValue_iff (m : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Euclidean m))) :
    u ∈ Set.range (localValue m p) ↔
      MemGagliardo m (1 - 1 / p) univ (u : Euclidean m → ℝ) (p := ENNReal.ofReal p) := by
  constructor
  · rintro ⟨v, rfl⟩
    apply (GagliardoSpace.memGagliardo_iff_exists_gagliardoSpace _).mpr
    refine ⟨v, ?_⟩
    simpa only [Measure.restrict_univ] using (localValue_coe_ae m p v).symm
  · intro hu
    let v : LocalSpace m p := GagliardoSpace.ofFunction (u : Euclidean m → ℝ) hu
    refine ⟨v, ?_⟩
    apply Lp.ext
    have hv : (GagliardoSpace.toLp m (1 - 1 / p) univ v : Euclidean m → ℝ)
        =ᵐ[volume] (u : Euclidean m → ℝ) := by
      simpa only [v, Measure.restrict_univ] using
        GagliardoSpace.toLp_ofFunction_apply_ae (u : Euclidean m → ℝ) hu
    exact (localValue_coe_ae m p v).trans hv

variable {m : ℕ} {Ω : Set (Euclidean (m + 1))}
    [atlas : SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) Ω]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]

/-- The finite Lp product of physical surface values and fractional coordinates. -/
abbrev ChartData :=
  WithLp (ENNReal.ofReal p) (Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω) ×
    PiLp (ENNReal.ofReal p) (fun _ : Fin atlas.N ↦ LocalSpace m p))

/-- The actual Lp discrepancy of a fractional coordinate and the localized
physical boundary value. -/
def coordinateCompatibility (i : Fin atlas.N) :
    ChartData (Ω := Ω) p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume : Measure (Euclidean m)) :=
  (localValue m p).comp
    ((PiLp.proj (ENNReal.ofReal p) (fun _ : Fin atlas.N ↦ LocalSpace m p) i).comp
      (WithLp.sndL (ENNReal.ofReal p) ℝ _ _)) -
    (SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i).comp
      (WithLp.fstL (ENNReal.ofReal p) ℝ _ _)

/-- Compatibility is a proved closed subspace of genuine boundary data. -/
def graphSubmodule : ClosedSubmodule ℝ (ChartData (Ω := Ω) p) where
  toSubmodule := (ContinuousLinearMap.pi (coordinateCompatibility (Ω := Ω) p)).ker
  isClosed' := (ContinuousLinearMap.pi (coordinateCompatibility (Ω := Ω) p)).isClosed_ker

/-- Actual W^(1-1/p,p) physical boundary data with the finite chart graph norm. -/
abbrev Space : Type := ↥((graphSubmodule (Ω := Ω) p).toSubmodule)

instance : CompleteSpace (Space (Ω := Ω) p) :=
  (graphSubmodule (Ω := Ω) p).isClosed'.completeSpace_coe

/-- The physical surface Lp value of fractional boundary data. -/
def physicalValue : Space (Ω := Ω) p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω) :=
  (WithLp.fstL (ENNReal.ofReal p) ℝ _ _).comp
    (graphSubmodule (Ω := Ω) p).toSubmodule.subtypeL

/-- Actual Gagliardo coordinates, with their full fractional norm. -/
def chartValue (i : Fin atlas.N) : Space (Ω := Ω) p →L[ℝ] LocalSpace m p :=
  (PiLp.proj (ENNReal.ofReal p) (fun _ : Fin atlas.N ↦ LocalSpace m p) i).comp
    ((WithLp.sndL (ENNReal.ofReal p) ℝ _ _).comp
      (graphSubmodule (Ω := Ω) p).toSubmodule.subtypeL)

/-- Fractional coordinates represent exactly the localized physical value. -/
theorem physical_chartValue (i : Fin atlas.N) (f : Space (Ω := Ω) p) :
    localValue m p (chartValue p i f) =
      SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i
        (physicalValue p f) := by
  have h := congrFun f.property i
  change localValue m p (chartValue p i f) -
    SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i
      (physicalValue p f) = 0 at h
  exact sub_eq_zero.mp h

/-- The physical datum uniquely determines all fractional coordinates. -/
theorem physicalValue_injective : Function.Injective (physicalValue (Ω := Ω) p) := by
  intro f g hfg
  have hsnd : f.val.snd = g.val.snd := by
    apply PiLp.ext
    intro i
    apply localValue_injective m p
    change localValue m p (chartValue p i f) = localValue m p (chartValue p i g)
    rw [physical_chartValue, physical_chartValue, hfg]
  apply Subtype.ext
  exact (WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).injective (Prod.ext hfg hsnd)

/-- The boundary graph contains exactly all physical data with the prescribed
actual fractional Gagliardo regularity; no boundary datum is lost. -/
theorem mem_range_physicalValue_iff
    (f : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω)) :
    f ∈ Set.range (physicalValue (Ω := Ω) p) ↔
      ∀ i : Fin atlas.N, MemGagliardo m (1 - 1 / p) univ
        (SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i f :
          Euclidean m → ℝ) (p := ENNReal.ofReal p) := by
  constructor
  · rintro ⟨v, rfl⟩ i
    apply (mem_range_localValue_iff m p _).mp
    exact ⟨chartValue p i v, physical_chartValue p i v⟩
  · intro hf
    have hex : ∀ i : Fin atlas.N, ∃ v : LocalSpace m p,
        localValue m p v =
          SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i f :=
      fun i ↦ (mem_range_localValue_iff m p _).mpr (hf i)
    choose w hw using hex
    let v : PiLp (ENNReal.ofReal p) (fun _ : Fin atlas.N ↦ LocalSpace m p) :=
      WithLp.toLp (ENNReal.ofReal p) w
    let data : ChartData (Ω := Ω) p := WithLp.toLp (ENNReal.ofReal p) (f, v)
    have hdata : data ∈ (graphSubmodule (Ω := Ω) p).toSubmodule := by
      change ContinuousLinearMap.pi (coordinateCompatibility (Ω := Ω) p) data = 0
      funext i
      change localValue m p (w i) -
        SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i f = 0
      exact sub_eq_zero.mpr (hw i)
    exact ⟨⟨data, hdata⟩, rfl⟩

/-- The genuine boundary norm has exactly the surface-plus-chart p-energy form. -/
theorem norm_rpow (hp : 1 < p) (f : Space (Ω := Ω) p) :
    ‖f‖ ^ p = ‖physicalValue p f‖ ^ p + ∑ i : Fin atlas.N, ‖chartValue p i f‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hP : 0 < (ENNReal.ofReal p).toReal := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using hp0
  have hpair : ‖f.val‖ ^ p = ‖f.val.fst‖ ^ p + ‖f.val.snd‖ ^ p := by
    rw [WithLp.prod_norm_eq_add hP, ENNReal.toReal_ofReal hp0.le]
    exact rpow_one_div_cancel
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) hp0.ne'
  have hpi : ‖f.val.snd‖ ^ p = ∑ i : Fin atlas.N, ‖f.val.snd i‖ ^ p := by
    rw [PiLp.norm_eq_sum hP, ENNReal.toReal_ofReal hp0.le]
    exact rpow_one_div_cancel
      (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) hp0.ne'
  change ‖f.val‖ ^ p = _
  rw [hpair, hpi]
  rfl

/-- The canonical bounded extension of genuine fractional boundary data. -/
def lift (hp : 1 < p) :
    Space (Ω := Ω) p →L[ℝ]
      SobolevSpace.GraphSpace.WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) Ω :=
  (SobolevSpace.Trace.C1.Fractional.FiniteExponent.lifting p hp).comp
    (ContinuousLinearMap.pi (chartValue (Ω := Ω) p))

/-- The actual geometric trace of the bounded lifting is exactly the original
physical boundary value. -/
theorem trace_lift (hp : 1 < p) (f : Space (Ω := Ω) p) :
    SobolevSpace.Trace.C1.traceLp p (lift p hp f) = physicalValue p f := by
  apply SobolevSpace.Trace.C1.Fractional.FiniteExponent.traceLp_lifting
  intro i
  have hphysical := physical_chartValue p i f
  have heq : (localValue m p (chartValue p i f) : Euclidean m → ℝ) =
      (SobolevSpace.Trace.C1.Fractional.localizedBoundaryCoordinates (ENNReal.ofReal p) i
        (physicalValue p f) : Euclidean m → ℝ) :=
    congrArg (fun v : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Euclidean m)) ↦
      (v : Euclidean m → ℝ)) hphysical
  exact (localValue_coe_ae m p (chartValue p i f)).symm.trans (EventuallyEq.of_eq heq)

end WeightedCalderon.BoundaryFractional
