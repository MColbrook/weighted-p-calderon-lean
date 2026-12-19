module
public import ActualHolderPDEGradientRepresentative
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.BoundedGradient
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.MeanSquare
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.Bounds
import Mathlib.Tactic
/-! The original interior Holder-coefficient PDE has an actual weak-gradient
reading with the SAME prescribed exponent on a smaller closed ball.
The first continuous reading, its compact gradient bound, the full-exponent
mean-square decay and actual Campanato representative are all constructed.
No gradient bound or Holder certificate is supplied. Attributed PDEAtlas
bounded-gradient/Campanato proofs and accepted first-gain gluing are reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_interior_patch_prescribed_gradient
    {n : ℕ} [Fact (0<n)] {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0<α) (hΛ : 0≤Λ) {K M γ : ℝ≥0}
    (hγ0 : 0<γ) (hγ1 : γ<1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) Ω)
    (hrep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] A i j)
    (hAbound : ∀ x∈Ω,∀ i j,‖A i j x‖≤Λ)
    (hell : ∀ x∈Ω,∀ ξ : Fin n → ℝ,
      α*∑ i,ξ i*ξ i≤∑ i,∑ j,A i j x*ξ j*ξ i)
    (u : H1SpaceOn n Ω) (F : Fin n → DerivLp n 2 Ω)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i,HolderOnWith M γ (f i) Ω)
    (hF : ∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f i)
    (hu : ∀ V : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V=
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)
    (P : EuclideanSpace ℝ (Fin n)) (hP : P∈Ω) :
    ∃ (r : ℝ) (C : ℝ≥0) (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      0<r ∧ closedBall P (2*r)⊆Ω ∧
      (∀ i,ContinuousOn (G i) (closedBall P r)) ∧
      (∀ i,HolderOnWith C γ (G i) (closedBall P r)) ∧
      ∀ i,G i =ᵐ[domainMeasure n (ball P r)]
        wkpCoordinateCLM (singleDerivIndex n i) u := by
  classical
  letI : NeZero n := ⟨(Fact.out : 0<n).ne'⟩
  obtain ⟨G0,hG0⟩ := exists_actual_continuous_gradient_of_holder_PDE
    hq2 hq hα hΛ hγ0 hγ1 hΩ a A hA hrep hAbound hell u F f hf hF hu
  obtain ⟨ρ,hρ,hRoom⟩ := Metric.isOpen_iff.mp hΩ P hP
  let R : ℝ := ρ/8
  have hR : 0<R := by dsimp only [R]; positivity
  have hClosedRoom : closedBall P (4*R)⊆Ω :=
    (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hRoom
  have hBound : ∀ i,∃ B : ℝ≥0,∀ x∈closedBall P (4*R),‖G0 i x‖≤(B : ℝ) := by
    intro i
    obtain ⟨b,hb⟩ := (isCompact_closedBall P (4*R)).exists_bound_of_continuousOn
      ((hG0 i).1.mono hClosedRoom)
    exact ⟨⟨max b 0,le_max_right _ _⟩,
      fun x hx => (hb x hx).trans (le_max_left _ _)⟩
  choose B hB using hBound
  let B0 : ℝ := 1+∑ i,(B i : ℝ)
  have hB0 : 0≤B0 := by dsimp only [B0]; positivity
  have hBLe (i : Fin n) : (B i : ℝ)≤B0 := by
    have hh := Finset.single_le_sum (f := fun j : Fin n => (B j : ℝ))
      (fun j _ => (B j).coe_nonneg) (Finset.mem_univ i)
    dsimp only [B0]
    linarith
  have hGradientBound (i : Fin n) :
      ∀ᵐ x ∂domainMeasure n (ball P (4*R)),
        ‖wkpCoordinateCLM (singleDerivIndex n i) u x‖≤B0 := by
    filter_upwards [((hG0 i).2).filter_mono
      (ae_mono (domainMeasure_le (ball_subset_closedBall.trans hClosedRoom))),
      ae_restrict_mem isOpen_ball.measurableSet] with x hx hxBall
    rw [←hx]
    exact (hB i x (ball_subset_closedBall hxBall)).trans (hBLe i)
  obtain ⟨C0,hC0,hEstimate⟩ := exists_meanSquare_gradient_estimate_of_bounded_gradient
    hq2 hq hα hΛ hB0 (K := K) (M := M) hγ1
  obtain ⟨L,hL,hRepresentative⟩ := exists_holderOnWith_representative_of_meanSquare (n := n) hγ0
  let Q : ℝ := C0*(B0^2+R^(2*(γ : ℝ)))/R^(2*(γ : ℝ))
  have hQ : 0<Q := by dsimp only [Q]; positivity
  let N : ℝ≥0 := ⟨Real.sqrt Q,Real.sqrt_nonneg Q⟩
  have hN : (N : ℝ)^2=Q := Real.sq_sqrt hQ.le
  have hSmall (y : EuclideanSpace ℝ (Fin n)) (hy : y∈ball P R) :
      ball y R⊆ball P (4*R) := by
    intro z hz
    have hh := dist_triangle z y P
    have hzy : dist z y<R := hz
    have hyP : dist y P<R := hy
    change dist z P<4*R
    linarith only [hh,hzy,hyP,hR]
  have hSmallΩ (y : EuclideanSpace ℝ (Fin n)) (hy : y∈ball P R) :
      ball y R⊆Ω := (hSmall y hy).trans (ball_subset_closedBall.trans hClosedRoom)
  have hOne (i : Fin n) :
      ∃ G : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn G (closedBall P (R/16)) ∧
        HolderOnWith (L*N) γ G (closedBall P (R/16)) ∧
        G =ᵐ[domainMeasure n (ball P (R/16))]
          wkpCoordinateCLM (singleDerivIndex n i) u := by
    let v : EuclideanSpace ℝ (Fin n) → ℝ :=
      Ω.indicator (wkpCoordinateCLM (singleDerivIndex n i) u)
    have hv : MemLp v 2 volume :=
      (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
    have hvrep {y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : ball y s⊆Ω) :
        v =ᵐ[volume.restrict (ball y s)]
          wkpCoordinateCLM (singleDerivIndex n i) u :=
      (ae_restrict_mem isOpen_ball.measurableSet).mono
        (fun z hz => indicator_of_mem (hs hz) _)
    have hav {y : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : ball y s⊆Ω) :
        (⨍ z in ball y s,‖v z-⨍ w in ball y s,v w‖^2)=
        (⨍ z in ball y s,‖wkpCoordinateCLM (singleDerivIndex n i) u z-
          ⨍ w in ball y s,wkpCoordinateCLM (singleDerivIndex n i) u w‖^2) := by
      rw [average_congr (hvrep hs)]
      exact average_congr ((hvrep hs).fun_comp (fun z =>
        ‖z-⨍ w in ball y s,wkpCoordinateCLM (singleDerivIndex n i) u w‖^2))
    have hOuter (y : EuclideanSpace ℝ (Fin n)) (hy : y∈ball P R) :
        (⨍ z in ball y R,‖wkpCoordinateCLM (singleDerivIndex n i) u z-
          ⨍ w in ball y R,wkpCoordinateCLM (singleDerivIndex n i) u w‖^2)≤B0^2 := by
      have hm : MemLp (wkpCoordinateCLM (singleDerivIndex n i) u) 2
          (volume.restrict (ball y R)) :=
        (Lp.memLp _).mono_measure (domainMeasure_le (hSmallΩ y hy))
      have hOsc := setAverage_norm_sub_average_sq_le hm (0 : ℝ)
      have hMean : (⨍ z in ball y R,
          ‖wkpCoordinateCLM (singleDerivIndex n i) u z‖^2)≤B0^2 := by
        apply setAverage_le_of_ae_bound (measure_ball_pos volume y hR).ne'
          measure_ball_lt_top.ne hm.norm.integrable_sq
        filter_upwards [(hGradientBound i).filter_mono
          (ae_mono (domainMeasure_le (hSmall y hy)))] with z hz
        nlinarith only [mul_nonneg (sub_nonneg.mpr hz)
          (add_nonneg hB0 (norm_nonneg (wkpCoordinateCLM (singleDerivIndex n i) u z)))]
      exact hOsc.trans (by simpa only [sub_zero] using hMean)
    have hCamp (y : EuclideanSpace ℝ (Fin n)) (hy : y∈ball P R)
        (s : ℝ) (hs : 0<s) (hsR : s≤R) :
        (⨍ z in closedBall y s,‖v z-⨍ w in closedBall y s,v w‖^2)≤
          (N*s^(γ : ℝ))^2 := by
      have hyΩ := hSmallΩ y hy (mem_ball_self hR)
      have hsΩ := (ball_subset_ball hsR).trans (hSmallΩ y hy)
      have hd := hEstimate hΩ a A hA hrep u F f hf hF hu y R hR
        (hSmallΩ y hy) (hAbound y hyΩ) (hell y hyΩ)
        (fun j => (hGradientBound j).filter_mono
          (ae_mono (domainMeasure_le (hSmall y hy)))) s hs hsR i
      rw [←hav hsΩ] at hd
      have hballs : closedBall y s =ᵐ[volume] ball y s :=
        (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
          (Measure.addHaar_closedBall_eq_addHaar_ball volume y s).le
          isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne).symm
      simp_rw [setAverage_congr hballs]
      calc
        _ ≤ C0*(s/R)^(2*(γ : ℝ))*(B0^2+R^(2*(γ : ℝ))) :=
          hd.trans (mul_le_mul_of_nonneg_left (add_le_add (hOuter y hy) le_rfl)
            (mul_nonneg hC0.le (Real.rpow_nonneg (div_nonneg hs.le hR.le) _)))
        _ = _ := by
          have hp := Real.rpow_mul_natCast hs.le (γ : ℝ) 2
          norm_num only [Nat.cast_ofNat] at hp
          rw [mul_pow (N : ℝ),hN,←hp,mul_comm (γ : ℝ) 2,Real.div_rpow hs.le hR.le]
          dsimp only [Q]
          field_simp [(Real.rpow_pos_of_pos hR (2*(γ : ℝ))).ne']
          <;> ring
    obtain ⟨G,hG,hHolder,hAE⟩ := hRepresentative v N
      (fun _ _ => hv.mono_measure Measure.restrict_le_self) P R hR hCamp
    have hClosedSub : closedBall P (R/16)⊆ball P (R/8) :=
      closedBall_subset_ball (by linarith)
    have hFinalSub : ball P (R/16)⊆Ω :=
      (ball_subset_ball (by linarith : R/16≤4*R)).trans
        (ball_subset_closedBall.trans hClosedRoom)
    refine ⟨G,hG.continuousOn,hHolder.mono hClosedSub,?_⟩
    exact (hAE.filter_mono (ae_mono (Measure.restrict_mono
      (ball_subset_ball (by linarith : R/16≤R/8)) le_rfl))).trans (hvrep hFinalSub)
  choose G hGC hGH hGAE using hOne
  refine ⟨R/16,L*N,G,by positivity,?_,hGC,hGH,hGAE⟩
  exact (closedBall_subset_closedBall (by linarith : 2*(R/16)≤4*R)).trans hClosedRoom

end WeightedCalderon.CriticalRegularity
