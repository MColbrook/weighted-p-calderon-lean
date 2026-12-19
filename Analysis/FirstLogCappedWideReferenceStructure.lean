module

public import CappedWideRelativeScale
public import FirstLogCappedChartWeightedTensorBounds
public import FirstLogCappedChartNormalizedBulkBounds
public import FirstLogCappedReferenceAnnularPositionBound

/-! First-log uniform adaptation by Codex AI of the attributed
genuine wide-annulus chart/reference bounds at the ORIGINAL sigma.
All constants precede the amplitude and original epsilon/L caps. Weighted
ellipticity and radial comparison give tensor bounds for every p>1. Actual
flux and pure position rows need only the true upper band. Composed reference
position rows additionally use the genuine smooth datum field and annulus.
No unknown-gradient continuity or boundary collar is asserted.
Codex AI; attributed actual chart/weight/chain
and relative-cap proofs are reused explicitly. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff InnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_chart_wide_relative_tensor_bounds
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (BLog : ℝ)
    (p theta D B : ℝ) (hp : 1<p)
    (htheta : 0<theta) (hthetaD : theta≤D) (hD : 1≤D) :
    ∃ alpha Lambda : ℝ,0<alpha ∧ 0≤Lambda ∧
      ∀ b : EuclideanSpace ℝ (Fin n)→ℝ,∀ mu eps L : ℝ,0 < mu → mu≤B → 0<eps → 1≤L →
      ∀ y∈K,|b (E.symm y)|≤BLog → ∀ z : EuclideanSpace ℝ (Fin n),
        theta*mu≤‖chartGradientMap E y z‖ → ‖chartGradientMap E y z‖≤D*mu →
        ‖cappedChartStateTensor E p eps L b y z‖≤Lambda*((eps+mu^2)^((p-2)/2)) ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          alpha*((eps+mu^2)^((p-2)/2))*‖v‖^2 ≤
            ⟪cappedChartStateTensor E p eps L b y z v,v⟫_ℝ := by
  obtain ⟨alpha0,Lambda0,halpha0,hLambda0,hTensor⟩ :=
    exists_first_log_uniform_capped_chart_weighted_tensor_bounds E hE hEi K hK hKt BLog p hp
  obtain ⟨aW,CW,haW,hCW,hWeight⟩ :=
    exists_uniform_capped_radial_weight_wide_relative_annulus
      (E := EuclideanSpace ℝ (Fin n)) p theta D B htheta hthetaD hD
  refine ⟨alpha0*aW,Lambda0*CW,mul_pos halpha0 haW,mul_nonneg hLambda0 hCW,?_⟩
  intro b mu eps L hmu hmuB heps hL y hy hb0 z hlo hhi
  have hLp : 0<L := zero_lt_one.trans_le hL
  obtain ⟨hloW,hhiW⟩ := hWeight mu eps L hmu hmuB heps hL
    (chartGradientMap E y z) hlo hhi
  obtain ⟨hNorm,hCoerc⟩ := hTensor b eps L heps hLp y hy hb0 z
  constructor
  · exact hNorm.trans ((mul_le_mul_of_nonneg_left hhiW hLambda0).trans_eq (by ring))
  · intro v
    have hh := mul_le_mul_of_nonneg_left hloW halpha0.le
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)
    exact (by nlinarith only [hh'] :
      (alpha0*aW)*((eps+mu^2)^((p-2)/2))*‖v‖^2 ≤
        alpha0*(cappedGradientBase eps L (chartGradientMap E y z)^((p-2)/2))*‖v‖^2).trans
          (hCoerc v)

theorem exists_first_log_uniform_capped_chart_wide_normalized_bulk_bounds
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p D B : ℝ) (hp : 1<p) (hD : 1≤D) :
    ∃ C : ℝ,0<C ∧ ∀ b : EuclideanSpace ℝ (Fin n)→ℝ,ContDiff ℝ ∞ b → ∀ mu eps L : ℝ,0 < mu → mu≤B → 0<eps → 1≤L →
      ∀ y∈K,|b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 → ∀ z : EuclideanSpace ℝ (Fin n),‖chartGradientMap E y z‖≤D*mu →
        (∀ i : Fin n,|cappedUnshiftedChartFlux E p eps L b (y,z) i| ≤
          C*((eps+mu^2)^((p-2)/2))*mu) ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (cappedUnshiftedChartFlux E p eps L b) (y,z) (v,0)‖≤
            C*((eps+mu^2)^((p-2)/2))*mu*‖v‖ := by
  have hDp : 0<D := zero_lt_one.trans_le hD
  obtain ⟨C0,hC0,hBulk⟩ := exists_first_log_uniform_capped_chart_normalized_bulk_bounds
    E hE hEi K hK hKt J0 J1 hJ1 p (D*B) hp
  let upper := max 1 ((D^2)^((p-2)/2))
  have hupper : 0<upper := zero_lt_one.trans_le (le_max_left _ _)
  let C := C0*upper*D
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro b hb mu eps L hmu hmuB heps hL y hy hb0 hb1 z hhi
  obtain ⟨hFlux,hPosition⟩ := hBulk b hb (D*mu) eps L (mul_pos hDp hmu)
    (mul_le_mul_of_nonneg_left hmuB hDp.le) heps hL y hy hb0 hb1 z hhi
  have hs := (constitutive_scale_fixed_dilation_bounds D ((p-2)/2) mu eps hD heps).2
  change (eps+(D*mu)^2)^((p-2)/2)≤upper*(eps+mu^2)^((p-2)/2) at hs
  have hfac : C0*((eps+(D*mu)^2)^((p-2)/2))*(D*mu) ≤
      C*((eps+mu^2)^((p-2)/2))*mu := by
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hC0.le (mul_pos hDp hmu).le)
    dsimp only [C]
    nlinarith only [hh]
  exact ⟨fun i => (hFlux i).trans hfac,fun v =>
    (hPosition v).trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg v))⟩

theorem exists_first_log_uniform_capped_wide_reference_position_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ 1 r)
    (p theta D B : ℝ) (hp : 1<p)
    (htheta : 0<theta) (hthetaD : theta≤D) (hD : 1≤D) :
    ∃ C : ℝ,0<C ∧ ∀ b : EuclideanSpace ℝ (Fin n)→ℝ,ContDiff ℝ ∞ b → ∀ mu eps L : ℝ,0 < mu → mu≤B → 0<eps → 1≤L →
      ∀ y∈K,|b (E.symm y)|≤J0 → ‖gradient b (E.symm y)‖≤J1 → ∀ k : Fin n,∀ t : ℝ,
        theta*mu≤‖chartGradientMap E y (r y+t • EuclideanSpace.single k 1)‖ →
        ‖chartGradientMap E y (r y+t • EuclideanSpace.single k 1)‖≤D*mu →
        ∀ v : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p eps L b
            (yy,r yy+t • EuclideanSpace.single k 1)) y v‖≤
              C*((eps+mu^2)^((p-2)/2))*(mu+1)*‖v‖ := by
  have hDp : 0<D := zero_lt_one.trans_le hD
  obtain ⟨C0,hC0,hPosition⟩ := exists_first_log_uniform_capped_reference_annular_position_bound
    E hE hEi K hK hKt J0 J1 hJ1 r hr p (theta/D) (D*B) hp
      (div_pos htheta hDp) ((div_le_one hDp).mpr hthetaD)
  let upper := max 1 ((D^2)^((p-2)/2))
  have hupper : 0<upper := zero_lt_one.trans_le (le_max_left _ _)
  let C := C0*upper*D
  have hC : 0<C := by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro b hb mu eps L hmu hmuB heps hL y hy hb0 hb1 k t hlo hhi v
  have hlo' : (theta/D)*(D*mu) ≤
      ‖chartGradientMap E y (r y+t • EuclideanSpace.single k 1)‖ := by
    have he : (theta/D)*(D*mu)=theta*mu := by field_simp [hDp.ne']
    rw [he]
    exact hlo
  have hp0 := hPosition b hb (D*mu) eps L (mul_pos hDp hmu)
    (mul_le_mul_of_nonneg_left hmuB hDp.le) heps hL y hy hb0 hb1 k t hlo' hhi v
  have hs := (constitutive_scale_fixed_dilation_bounds D ((p-2)/2) mu eps hD heps).2
  change (eps+(D*mu)^2)^((p-2)/2)≤upper*(eps+mu^2)^((p-2)/2) at hs
  have hsize : D*mu+1≤D*(mu+1) := by nlinarith only [hD]
  have hs0 : 0≤(eps+(D*mu)^2)^((p-2)/2) := Real.rpow_nonneg (by positivity) _
  have hU0 : 0≤upper*(eps+mu^2)^((p-2)/2) := by positivity
  have hfac : C0*((eps+(D*mu)^2)^((p-2)/2))*(D*mu+1) ≤
      C*((eps+mu^2)^((p-2)/2))*(mu+1) := by
    have hh := mul_le_mul hs hsize (by positivity : 0≤D*mu+1) hU0
    have hh' := mul_le_mul_of_nonneg_left hh hC0.le
    dsimp only [C]
    nlinarith only [hh']
  exact hp0.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg v))

end WeightedCalderon.CriticalRegularity
