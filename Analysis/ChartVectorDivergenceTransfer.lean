module

public import PDE.Elliptic.Regularity.Boundary.Flux.CutoffIdentity
public import PDE.Elliptic.Regularity.Boundary.Flux.LoadExtension

/-!
# Actual linear Piola transfer of a vector-divergence-load equation

The physical matrix flux and vector load are both transported by the genuine
Piola map. The source all-H10 identity is rewritten as the zero-divergence
identity for their actual L2 sum; genuine chart transfer then proves the
cutoff halfspace identity. No autonomous nonlinear chart equation is used.
Author: Codex AI. Reuse PDEAtlas Team Apache-2.0
actual flux/test/density/change-of-variables proofs and Mathlib Lp AE algebra.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Boundary
open scoped ENNReal RealInnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem actual_piolaTransform_add {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (q f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    piolaTransform E (fun x => q x+f x) y = piolaTransform E q y+piolaTransform E f y := by
  simp only [piolaTransform,map_add,smul_add]

 theorem actual_chart_Lp_add_inverse_ae {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (q f : Fin n → DerivLp n 2 Ω) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ (A.chart a).target →
      ∀ i, (q i+f i) ((A.chart a).symm y)=q i ((A.chart a).symm y)+f i ((A.chart a).symm y) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have hadd : (fun x => fun i => (q i+f i) x) =ᵐ[domainMeasure n Ω] (fun x => fun i => q i x+f i x) := by
    filter_upwards [ae_all_iff.2 (fun i => Lp.coeFn_add (q i) (f i))] with x hx
    exact funext hx
  have hlocal : (fun y => fun i => (q i+f i) (E.symm y)) =ᵐ[domainMeasure n E.target]
      (fun y => fun i => q i (E.symm y)+f i (E.symm y)) :=
    (quasiMeasurePreserving_partialHomeomorph (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a)).ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset hsource hadd)
  have himp := (ae_restrict_iff' E.open_target.measurableSet).mp hlocal
  filter_upwards [ae_restrict_of_ae himp,
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hy hyupper hyT
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hyT,hyupper⟩
  exact congrFun (hy hyE)

 theorem actual_chart_vector_divergence_cutoff_identity {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (q f : Fin n → DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪q i,derivCoordCLM i v⟫)= -(∑ i,⟪f i,derivCoordCLM i v⟫))
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun ⊆ (A.chart a).target)
    (Q F : Fin n → DerivLp n 2 (HalfSpace.upper n))
    (hQ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      ∀ i,Q i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i)
    (hF : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      ∀ i,F i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => f j x)) y) i)
    (v : H10SpaceOn n (HalfSpace.upper n)) :
    (∑ i,⟪Q i,derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫)=
      -(∑ i,⟪F i,derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫) := by
  have htotal : ∀ w : H10SpaceOn n Ω,
      (∑ i,⟪q i+f i,derivCoordCLM i w⟫)=⟪(0 : DerivLp n 2 Ω),baseCoordCLM w⟫ := by
    intro w
    simp only [inner_add_left,Finset.sum_add_distrib,inner_zero_left]
    rw [hweak w]
    ring
  have hsum : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n), y ∈ tsupport χ.toFun →
      ∀ i,(Q i+F i) y=
        (piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => (q j+f j) x)) y) i := by
    filter_upwards [hQ,hF,actual_chart_Lp_add_inverse_ae A a q f,
      ae_all_iff.2 (fun i => Lp.coeFn_add (Q i) (F i))] with y hq hf hadd htarget hy i
    have hv : WithLp.toLp 2 (fun j => (q j+f j) ((A.chart a).symm y))=
        WithLp.toLp 2 (fun j => q j ((A.chart a).symm y))+
          WithLp.toLp 2 (fun j => f j ((A.chart a).symm y)) := by
      ext j
      exact hadd (hχ hy) j
    rw [htarget i]
    simp only [Pi.add_apply]
    rw [hq hy i,hf hy i]
    simp only [piolaTransform,hv,map_add,smul_add,PiLp.add_apply]
  obtain ⟨C,hC,hload⟩ := exists_chartLoad_extension A a
  obtain ⟨Z,hZ,hZa⟩ := hload (0 : DerivLp n 2 Ω)
  have hZzero : Z=0 := norm_eq_zero.mp (le_antisymm (by simpa using hZ) (norm_nonneg Z))
  have h := weakFlux_chartPullback_cutoff_identity A a (fun i => q i+f i)
    (0 : DerivLp n 2 Ω) htotal χ hχ (fun i => Q i+F i) Z hsum
    (by filter_upwards [hZa] with y hy hys;exact hy (hχ hys)) v
  rw [hZzero] at h
  simp only [inner_add_left,Finset.sum_add_distrib,inner_zero_left] at h
  linarith

end WeightedCalderon.CriticalRegularity
