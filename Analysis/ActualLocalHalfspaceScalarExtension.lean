module
public import RelativeHalfspaceCutoffHolderJet
public import ClosedUpperHalfBallGeometry
public import SmoothCompactHolderBounds
public import FiniteCompactSmoothPartition
public import WeightedReflectionHolder

/-! An ACTUAL local closed-halfspace scalar jet yields ONE global scalar C1
extension with the SAME Holder exponent. The cutoff is genuinely constructed
from a finite smooth partition; its budgets precede all unknowns. A true
nonexpansive retraction gives bounded global scalar/vector auxiliaries,
without declaring their jet to be a global derivative. Relative cutoff
localization proves the scalar derivative on the ENTIRE closed halfspace;
the literal finite scalar reflection then gives the actual ambient scalar.
Codex AI; the separately reviewed Mathlib partition,
compact cutoff, and PDEAtlas scalar reflection proofs are reused/attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric SobolevSpace
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped Topology NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_uniform_actual_local_halfspace_scalar_C1_holder_extension
    {m : ℕ} (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P (Fin.last m) = 0)
    (r : ℝ) (hr : 0 < r) (M0 N C a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ A : ℝ≥0,
      ∀ (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        (J : EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ),
        ‖u P‖ ≤ M0 →
        (∀ x ∈ ball P r ∩ {x | 0 ≤ x (Fin.last m)},‖J x‖ ≤ N) →
        HolderOnWith C a J (ball P r ∩ {x | 0 ≤ x (Fin.last m)}) →
        (∀ x ∈ ball P r ∩ {x | 0 ≤ x (Fin.last m)},
          HasFDerivWithinAt u (J x) {y | 0 ≤ y (Fin.last m)} x) →
        ∃ g : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
          ContDiff ℝ 1 g ∧
          EqOn g u (closedBall P (r/4) ∩ {x | 0 ≤ x (Fin.last m)}) ∧
          HolderWith A a (fderiv ℝ g) ∧ HasFDerivAt g (J P) P := by
  classical
  let E := EuclideanSpace ℝ (Fin (m+1))
  let H : Set E := {x | 0 ≤ x (Fin.last m)}
  let K : Set E := closedBall P (3*r/4) ∩ H
  have hHClosed : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hHConvex : Convex ℝ H := by
    change Convex ℝ ((EuclideanSpace.proj (Fin.last m) : E →L[ℝ] ℝ).toLinearMap ⁻¹' Ici 0)
    exact (convex_Ici (0 : ℝ)).linear_preimage _
  have hKClosed : IsClosed K := isClosed_closedBall.inter hHClosed
  have hKConvex : Convex ℝ K := (convex_closedBall P (3*r/4)).inter hHConvex
  have hPK : P ∈ K := ⟨mem_closedBall_self (by positivity),by change 0 ≤ P (Fin.last m); rw [hP]⟩
  have hKBig : K ⊆ ball P r ∩ H := by
    intro x hx
    refine ⟨?_,hx.2⟩
    have hd : dist x P ≤ 3*r/4 := hx.1
    change dist x P < r
    linarith only [hd,hr]
  let V : Unit → Set E := fun _ => ball P (r/2)
  have hCover : closedBall P (r/4) ⊆ ⋃ i : Unit,V i := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨(),?_⟩
    have hd : dist x P ≤ r/4 := hx
    change dist x P < r/2
    linarith only [hd,hr]
  obtain ⟨weights,hWeights,hSum⟩ :=
    exists_actual_finite_compact_smooth_partition (closedBall P (r/4))
      (isCompact_closedBall P (r/4)) V (fun _ => isOpen_ball)
      (fun _ => Metric.isBounded_ball) hCover
  let χ := weights ()
  have hχ : ContDiff ℝ ∞ χ := (hWeights ()).1
  have hχc : HasCompactSupport χ := (hWeights ()).2.1
  have hχU : tsupport χ ⊆ ball P (r/2) := (hWeights ()).2.2
  have hχOne : EqOn χ (fun _ => (1 : ℝ)) (closedBall P (r/4)) := by
    intro x hx
    simpa only [χ,Fintype.sum_unique] using hSum x hx
  obtain ⟨Cχ,Cχd,Mχ,Mχd,hχH,hχdH,hχM,hχdM⟩ :=
    exists_smooth_compact_scalar_cutoff_bounds χ hχ hχc a ha1
  let M : ℝ≥0 := M0+N*⟨3*r/4,by positivity⟩
  obtain ⟨Acut,hCut⟩ := exists_uniform_relative_halfspace_cutoff_holder_jet_constant
    (ball P (r/2)) χ (hχ.of_le (by simp)) hχc hχU
    Cχ Cχd Mχ Mχd M N C a ha ha1 hχH hχdH hχM hχdM
  obtain ⟨A,hRef⟩ := exists_uniform_reflected_derivative_holder_constant
    (Fin.last m) 1 le_rfl Acut a
  refine ⟨A,?_⟩
  intro u J huP hJNorm hJHolder hJet
  have hJetK : ∀ x ∈ K,HasFDerivWithinAt u (J x) K x :=
    fun x hx => (hJet x (hKBig hx)).mono inter_subset_right
  obtain ⟨uExt,JExt,huEq,hJEq,huLip,hJH,huNorm,hJN⟩ :=
    exists_actual_global_bounded_extensions_of_convex_scalar_jet
      K hKClosed hKConvex u J P hPK (3*r/4) (M0 : ℝ) (by positivity)
      N C a (fun x hx => hx.1) huP hJetK (fun x hx => hJNorm x (hKBig hx))
      (hJHolder.mono hKBig)
  have hUNorm : ∀ x,‖uExt x‖ ≤ M := by
    intro x
    change ‖uExt x‖ ≤ (M0 : ℝ)+(N : ℝ)*(3*r/4)
    exact huNorm x
  have hExtJet : ∀ x ∈ ball P (r/2),0 ≤ x (Fin.last m) →
      HasFDerivWithinAt uExt (JExt x) H x := by
    intro x hx hxH
    have hxρ : x ∈ ball P (3*r/4) := by
      have hd : dist x P < r/2 := hx
      change dist x P < 3*r/4
      linarith only [hd,hr]
    have hxK : x ∈ K := ⟨ball_subset_closedBall hxρ,hxH⟩
    have hxBig : x ∈ ball P r ∩ H := hKBig hxK
    have he : uExt =ᶠ[nhdsWithin x H] u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxρ),
        self_mem_nhdsWithin] with y hyBall hyH
      exact huEq ⟨ball_subset_closedBall hyBall,hyH⟩
    rw [hJEq hxK]
    exact (hJet x hxBig).congr_of_eventuallyEq he (huEq hxK)
  obtain ⟨hFC,hFCont,hFH,hFN,hFD⟩ :=
    hCut uExt JExt huLip hUNorm hJH hJN hExtJet
  let f := fun x => χ x*uExt x
  let F := fun x => χ x • JExt x+uExt x • fderiv ℝ χ x
  let g := weightedReflectionFun (Fin.last m) 1 f
  have hg : ContDiff ℝ 1 g :=
    contDiff_succ_weightedReflectionFun (Fin.last m) 0
      (contDiff_zero.mpr hFCont) hFD
  have hDf : fderiv ℝ g = fun x =>
      if x (Fin.last m)<0 then
        ∑ j,reflectionCoeff 1 j •
          ((F (normalDilation (Fin.last m) (reflectionNode 1 j) x)).comp
            (normalDilation (Fin.last m) (reflectionNode 1 j)))
      else F x := by
    funext x
    exact (hasFDerivAt_weightedReflectionFun (Fin.last m) (by norm_num : 1≤1) hFD x).fderiv
  have hGHolder : HolderWith A a (fderiv ℝ g) := by
    rw [hDf]
    exact hRef F (hFH.holderOnWith H)
  have hCoreK : closedBall P (r/4) ∩ H ⊆ K := by
    intro x hx
    refine ⟨?_,hx.2⟩
    have hd : dist x P ≤ r/4 := hx.1
    change dist x P ≤ 3*r/4
    linarith only [hd,hr]
  have hGEq : EqOn g u (closedBall P (r/4) ∩ H) := by
    intro x hx
    have hn : ¬x (Fin.last m)<0 := not_lt.mpr hx.2
    change weightedReflectionFun (Fin.last m) 1 f x = u x
    simp only [weightedReflectionFun,if_neg hn,f,hχOne hx.1,one_mul,huEq (hCoreK hx)]
  have hχGerm : χ =ᶠ[nhds P] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r/4))]
      with x hx
    exact hχOne (ball_subset_closedBall hx)
  have hDχ : fderiv ℝ χ P = 0 := by
    have he := (hχGerm.fderiv (𝕜 := ℝ)).self_of_nhds
    rw [he]
    exact (hasFDerivAt_const (1 : ℝ) P).fderiv
  have hFP : F P = J P := by
    simp only [F,hχGerm.self_of_nhds,hDχ,one_smul,smul_zero,add_zero,hJEq hPK]
  have hGP : HasFDerivAt g (J P) P := by
    have hn : ¬P (Fin.last m)<0 := by rw [hP]; exact lt_irrefl 0
    have hd : HasFDerivAt g (F P) P := by
      simpa only [if_neg hn] using
        hasFDerivAt_weightedReflectionFun (Fin.last m) (by norm_num : 1≤1) hFD P
    rw [hFP] at hd
    exact hd
  exact ⟨g,hg,hGEq,hGHolder,hGP⟩

end WeightedCalderon.CriticalRegularity
