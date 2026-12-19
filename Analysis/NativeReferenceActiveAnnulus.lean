module

public import ChartNormalAnnulus
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Cutoffs

/-! Actual two-state physical annulus from the true local component amplitude.
The compact datum budget and chart geometry are chosen before every state,
radius and amplitude. A genuine smooth local cutoff feeds the actual
tangential trace theorem; the SAME native full normal coordinate provides
the lower band on the actual active set. Both physical gradients are
therefore in one displayed annulus, without an annulus premise, unknown
gradient continuity or a boundary derivative certificate.
Reuse attributed actual local datum/reference bands, compact inverse
geometry and pinned PDEAtlas genuine ball cutoffs.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_reference_active_annulus {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ K0 θ : ℝ,0<K0 ∧ 0<θ ∧ θ≤1 ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (P : EuclideanSpace ℝ (Fin m)) (R μ : ℝ),0<R → R≤μ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) R →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Pfield := nativeH1GradientField D (W+H)
      let Rfield := nativeH1NormalReferenceField D W H (Fin.last m)
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        x∈ball (joinTangentialNormal (P,0)) R →
        μ/2≤|wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| →
        θ*(K0*μ)≤‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖≤K0*μ ∧
        θ*(K0*μ)≤‖chartGradientMap E x (Rfield.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Rfield.val (baseIndex (m+1) 1) x)‖≤K0*μ := by
  obtain ⟨C,hC,hband⟩ := exists_actual_full_normal_reference_local_band f hf hfc
  obtain ⟨K0,θ,hK0,hθ,hθ1,hAnn⟩ :=
    exists_actual_chart_full_normal_annulus E hE hEi K hK hKt C hC.le
  obtain ⟨D0,hD0,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
    (n := m+1)
  refine ⟨K0,θ,hK0,hθ,hθ1,?_⟩
  intro W H hW hH P R μ hR hRμ hcap D Pfield Rfield
  have hμ : 0<μ := hR.trans_le hRμ
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut (joinTangentialNormal (P,0)) (R/2) R
    (by positivity) (by linarith)
  have hηP : η.toFun (joinTangentialNormal (P,0))=1 := by
    apply hone
    simp only [mem_closedBall,dist_self]
    positivity
  have hb := hband W H hW hH (ball (joinTangentialNormal (P,0)) R) η hη hη01
    P hηP μ hμ.le hcap
  filter_upwards [hb] with x hx
  intro hxK hxball hxactive
  obtain ⟨hpb,hrb,hpn,hrn,hpk,hrk⟩ := hx hxball
  have hd : dist x (joinTangentialNormal (P,0))≤μ :=
    (mem_ball.mp hxball).le.trans hRμ
  exact hAnn μ hμ (joinTangentialNormal (P,0)) x hxK
    (Pfield.val (baseIndex (m+1) 1) x) (Rfield.val (baseIndex (m+1) 1) x)
    (Fin.last m) hpb hrb hd (by rw [hpk];exact hxactive) (hrk.trans hpk.symm)

end WeightedCalderon.CriticalRegularity
