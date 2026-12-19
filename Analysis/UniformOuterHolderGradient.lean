module
public import UniformOuterRadiusMeanSquareGradient
public import ActualHalfballPowerTraceError
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.MeanSquare
import Mathlib.Tactic

/-!
Quantitative Holder representatives of the TRUE weak gradient at every small
outer radius. No gradient bound or representative is assumed. The actual
Campanato estimate, genuine Haar volumes, actual L2 zero extension and the
pinned PDEAtlas representative theorem construct the fields and their precise
radius-dependent Holder constant. Adapted with attribution from PDEAtlas
Variable/HolderGradient.lean (Apache 2.0, PDEAtlas Team); Mathlib measure,
quadratic and real-power proofs reused. New integration: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Module SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_L2_ball_average_norm_sq_le_double
    {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLp v 2 volume)
    (P Q : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hsub : ball Q r ⊆ ball P (2*r)) :
    (⨍ x in ball Q r,‖v x‖^2) ≤ (2:ℝ)^n*(⨍ x in ball P (2*r),‖v x‖^2) := by
  have hs : 0 < volume.real (ball Q r) :=
    ENNReal.toReal_pos (measure_ball_pos volume Q hr).ne' measure_ball_lt_top.ne
  have hScale : volume.real (ball P (2*r)) = (2:ℝ)^n*volume.real (ball Q r) := by
    have hh := Measure.addHaar_ball_mul_of_pos
      (volume : Measure (EuclideanSpace ℝ (Fin n))) P (by norm_num : (0:ℝ)<2) r
    rw [← Measure.addHaar_ball_center volume Q r] at hh
    have hReal := congrArg ENNReal.toReal hh
    simpa only [measureReal_def,finrank_euclideanSpace,Fintype.card_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤2^n)] using hReal
  exact actual_nonnegative_setAverage_le_of_volume_bound volume hs
    measure_ball_lt_top.ne hsub hScale.le hv.norm.integrable_sq.integrableOn
    (fun _ => sq_nonneg _)

theorem exists_uniform_outer_holder_gradient
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ρ C : ℝ,0 < ρ ∧ ρ ≤ 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},IsOpen Ω →
      ∀ (a : Fin n → Fin n → DerivLp n ∞ Ω)
        (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i j,HolderOnWith K γ (A i j) Ω) →
      (∀ i j,(a i j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] A i j) →
      (∀ x ∈ Ω,∀ i j,‖A i j x‖ ≤ Λ) →
      (∀ x ∈ Ω,∀ ξ : Fin n → ℝ,
        α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) →
      ∀ (u : H1SpaceOn n Ω) (F : Fin n → DerivLp n 2 Ω)
        (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i,HolderOnWith M γ (f i) Ω) →
      (∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] f i) →
      (∀ V : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
          ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ ρ → ball z R ⊆ Ω →
      ∀ i : Fin n,∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous g ∧
        HolderOnWith
          (Real.toNNReal (C*Real.sqrt
            ((∑ j : Fin n,⨍ x in ball z R,
              ‖wkpCoordinateCLM (singleDerivIndex n j) u x‖^2)+1)/
                R^((γ/2 : ℝ≥0) : ℝ)))
          (γ/2) g (ball z (R/32)) ∧
        g =ᵐ[volume.restrict (ball z (R/32))]
          wkpCoordinateCLM (singleDerivIndex n i) u := by
  classical
  letI : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  obtain ⟨ρ,C0,hρ,hρ1,hC0,hEstimate⟩ :=
    exists_uniform_outer_meanSquare_gradient_estimate
      hq2 hq hα hΛ (K := K) (M := M) hγ0 hγ1
  have hβ : (0:ℝ≥0) < γ/2 := div_pos hγ0 (by norm_num)
  have hβeq : 2*((γ/2 : ℝ≥0) : ℝ)=(γ : ℝ) := by push_cast; ring
  obtain ⟨L,hL,hRepresentative⟩ :=
    exists_holderOnWith_representative_of_meanSquare (n := n) hβ
  let Afix : ℝ := C0*(2:ℝ)^(γ : ℝ)*((2:ℝ)^n+1)
  have hAfix : 0 < Afix := by dsimp only [Afix]; positivity
  let C : ℝ := (L : ℝ)*Real.sqrt Afix
  have hC : 0 < C := mul_pos (by exact_mod_cast hL) (Real.sqrt_pos.mpr hAfix)
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro Ω hΩ a A hA hrep hAbound hell u F f hf hF hu z R hR hRρ hsub
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    Ω.indicator (wkpCoordinateCLM (singleDerivIndex n j) u)
  have hv (j : Fin n) : MemLp (v j) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hvrep (j : Fin n) {x : EuclideanSpace ℝ (Fin n)} {s : ℝ}
      (hxs : ball x s ⊆ Ω) :
      v j =ᵐ[volume.restrict (ball x s)]
        wkpCoordinateCLM (singleDerivIndex n j) u :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono
      (fun y hy => indicator_of_mem (hxs hy) _)
  let E := ∑ j : Fin n,⨍ x in ball z R,
    ‖wkpCoordinateCLM (singleDerivIndex n j) u x‖^2
  have hE : 0 ≤ E :=
    Finset.sum_nonneg fun _ _ => average_nonneg fun _ => sq_nonneg _
  let P : ℝ := Afix*(E+1)/R^(γ : ℝ)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg hAfix.le (by linarith only [hE]))
    (Real.rpow_nonneg hR.le _)
  let N : ℝ≥0 := ⟨Real.sqrt P,Real.sqrt_nonneg P⟩
  have hN : (N : ℝ)^2=P := Real.sq_sqrt hP
  have hRad : (R/4)/8=R/32 := by ring
  have hRHalf : 0 < R/2 := half_pos hR
  have hHalfρ : R/2 ≤ ρ := (by linarith only [hR] : R/2 ≤ R).trans hRρ
  intro i
  have hav {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hxs : ball x s ⊆ Ω) :
      (⨍ y in ball x s,‖v i y-⨍ w in ball x s,v i w‖^2) =
      ⨍ y in ball x s,‖wkpCoordinateCLM (singleDerivIndex n i) u y-
        ⨍ w in ball x s,wkpCoordinateCLM (singleDerivIndex n i) u w‖^2 := by
    rw [average_congr (hvrep i hxs)]
    exact average_congr ((hvrep i hxs).fun_comp (fun t =>
      ‖t-⨍ w in ball x s,wkpCoordinateCLM (singleDerivIndex n i) u w‖^2))
  have hcamp (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball z (R/4))
      (s : ℝ) (hs : 0 < s) (hsR : s ≤ R/4) :
      (⨍ y in closedBall x s,‖v i y-⨍ w in closedBall x s,v i w‖^2) ≤
        (N*s^((γ/2 : ℝ≥0) : ℝ))^2 := by
    have hContain : ball x (R/2) ⊆ ball z R := by
      intro y hy
      apply (dist_triangle y x z).trans_lt
      have hd : dist y x < R/2 := hy
      have hdx : dist x z < R/4 := hx
      linarith only [hd,hdx,hR]
    have hxsub : ball x (R/2) ⊆ Ω := hContain.trans hsub
    have hxΩ : x ∈ Ω := hxsub (mem_ball_self hRHalf)
    have hSmall : ball x s ⊆ Ω :=
      (ball_subset_ball (by linarith only [hsR,hR] : s ≤ R/2)).trans hxsub
    have hEach (j : Fin n) :
        (⨍ y in ball x (R/2),‖wkpCoordinateCLM (singleDerivIndex n j) u y‖^2) ≤
          (2:ℝ)^n*(⨍ y in ball z R,
            ‖wkpCoordinateCLM (singleDerivIndex n j) u y‖^2) := by
      have ha1 := average_congr ((hvrep j hxsub).fun_comp (fun t : ℝ => ‖t‖^2))
      have ha2 := average_congr ((hvrep j hsub).fun_comp (fun t : ℝ => ‖t‖^2))
      simp only [Function.comp_def] at ha1 ha2
      rw [← ha1,← ha2]
      have hh := actual_L2_ball_average_norm_sq_le_double (hv j) z x hRHalf
        (by simpa only [show 2*(R/2)=R by ring] using hContain)
      simpa only [show 2*(R/2)=R by ring] using hh
    have hMid : (∑ j : Fin n,⨍ y in ball x (R/2),
        ‖wkpCoordinateCLM (singleDerivIndex n j) u y‖^2) ≤ (2:ℝ)^n*E := by
      simpa only [E,Finset.mul_sum] using
        Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hEach j)
    have hBudget : (∑ j : Fin n,⨍ y in ball x (R/2),
        ‖wkpCoordinateCLM (singleDerivIndex n j) u y‖^2)+1 ≤
          ((2:ℝ)^n+1)*(E+1) := by
      nlinarith only [hMid,hE,pow_nonneg (by norm_num : (0:ℝ)≤2) n]
    have hd := hEstimate hΩ a A hA hrep u F f hf hF hu x (R/2)
      hRHalf hHalfρ hxsub (hAbound x hxΩ) (hell x hxΩ)
      s hs (by linarith only [hsR,hR] : s ≤ R/2) i
    rw [← hav hSmall] at hd
    have hballs : closedBall x s =ᵐ[volume] ball x s :=
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume x s).le
        isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simp_rw [setAverage_congr hballs]
    calc
      _ ≤ C0*(s/(R/2))^(γ : ℝ)*(((2:ℝ)^n+1)*(E+1)) :=
        hd.trans (mul_le_mul_of_nonneg_left hBudget
          (mul_nonneg hC0.le (Real.rpow_nonneg (div_nonneg hs.le hRHalf.le) _)))
      _ = _ := by
        have hp := Real.rpow_mul_natCast hs.le ((γ/2 : ℝ≥0) : ℝ) 2
        norm_num only [Nat.cast_ofNat] at hp
        rw [mul_pow (N : ℝ),hN,← hp,mul_comm ((γ/2 : ℝ≥0) : ℝ) 2,hβeq,
          Real.div_rpow hs.le hRHalf.le,Real.div_rpow hR.le (by norm_num : (0:ℝ)≤2)]
        dsimp only [P,Afix]
        field_simp [(Real.rpow_pos_of_pos hR (γ : ℝ)).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (γ : ℝ)).ne']
        <;> ring
  obtain ⟨g,hg,hgHolder,hgAE⟩ := hRepresentative (v i) N
    (fun _ _ => (hv i).mono_measure Measure.restrict_le_self)
    z (R/4) (by positivity) hcamp
  rw [hRad] at hgHolder hgAE
  have hPow : (R^((γ/2 : ℝ≥0) : ℝ))^2=R^(γ : ℝ) := by
    rw [← Real.rpow_mul_natCast hR.le ((γ/2 : ℝ≥0) : ℝ) 2]
    congr 1
    norm_num only [Nat.cast_ofNat]
    exact (mul_comm _ _).trans hβeq
  have hSquare : (Real.sqrt Afix*Real.sqrt (E+1)/
      R^((γ/2 : ℝ≥0) : ℝ))^2=P := by
    rw [div_pow,mul_pow,Real.sq_sqrt hAfix.le,Real.sq_sqrt (by linarith only [hE]),hPow]
  have hSqrt : Real.sqrt P=Real.sqrt Afix*Real.sqrt (E+1)/
      R^((γ/2 : ℝ≥0) : ℝ) := by
    have hLeft := Real.sq_sqrt hP
    have hRight : 0 ≤ Real.sqrt Afix*Real.sqrt (E+1)/
        R^((γ/2 : ℝ≥0) : ℝ) := by positivity
    nlinarith only [hLeft,hSquare,hRight,Real.sqrt_nonneg P]
  have hCoeff : 0 ≤ C*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ) := by positivity
  have hConstant : L*N=Real.toNNReal
      (C*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ)) := by
    apply Subtype.ext
    change (L : ℝ)*Real.sqrt P=
      (Real.toNNReal (C*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ)) : ℝ)
    rw [Real.coe_toNNReal _ hCoeff,hSqrt]
    dsimp only [C]
    ring
  rw [hConstant] at hgHolder
  refine ⟨g,hg,hgHolder,hgAE.trans ?_⟩
  exact hvrep i ((ball_subset_ball (by linarith only [hR] : R/32 ≤ R)).trans hsub)

end WeightedCalderon.CriticalRegularity
