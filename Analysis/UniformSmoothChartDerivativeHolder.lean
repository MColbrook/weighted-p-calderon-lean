module

public import CompactSmoothMapBounds
public import CompactChartLocalLipschitz
public import HolderDerivativeComposition

/-! A fixed actual smooth chart transports normalized derivative Holder bounds
with constants chosen before EVERY scalar state, centre, radius and amplitude.
A compact smooth realization and its genuine global derivative bounds are
constructed; real germs and the actual chain rule recover the original map.
No chart-Lipschitz, derivative budget or transported Holder certificate is
supplied. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_actual_smooth_chart_normalized_fderiv_holder
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : EuclideanSpace ℝ (Fin n) → F) (hS : ContDiff ℝ ∞ S)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (Ch Mu a : ℝ≥0) (ha : a ≤ 1) :
    ∃ (R0 η : ℝ) (C : ℝ≥0), 0 < R0 ∧ R0 ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (u : F → ℝ) (y : EuclideanSpace ℝ (Fin n)) (R amp : ℝ),
      y ∈ K → 0 < R → R ≤ R0 → 0 < amp →
      (∀ x ∈ ball (S y) (R/2048), DifferentiableAt ℝ u x) →
      HolderOnWith (Real.toNNReal ((Ch : ℝ)*amp/R^(a : ℝ))) a (fderiv ℝ u)
        (ball (S y) (R/2048)) →
      (∀ x ∈ ball (S y) (R/2048), ‖fderiv ℝ u x‖ ≤ (Mu : ℝ)*amp) →
      (∀ x ∈ ball y (η*R), DifferentiableAt ℝ (u ∘ S) x) ∧
      HolderOnWith (Real.toNNReal ((C : ℝ)*amp/R^(a : ℝ))) a
        (fderiv ℝ (u ∘ S)) (ball y (η*R)) := by
  classical
  obtain ⟨f,V,L,Ld,B,hf,hfc,hV,hKV,hGerm,hL,hLd,hB,hLip,hLipD,hBound⟩ :=
    exists_actual_compact_smooth_map_near_compact S hS K hK
  obtain ⟨r0,Croom,hr0,hCroom,hRoom⟩ :=
    exists_uniform_compact_chart_local_lipschitz S (hS.of_le (by simp)) K V hK hV hKV
  let R0 : ℝ := min r0 1
  let η : ℝ := 1/(4096*(L : ℝ))
  let Kd : ℝ≥0 := Ld+2*B
  let C : ℝ≥0 := (Ch*L^(a : ℝ))*B+Mu*Kd
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hL)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    have hlr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hFDHolder : HolderWith Kd a (fderiv ℝ f) :=
    holderWith_of_bounded_lipschitz (fderiv ℝ f) Ld B a ha hLipD hBound
  refine ⟨R0,η,C,lt_min hr0 zero_lt_one,min_le_right _ _,hη,hη1,?_⟩
  intro u y R amp hy hR hRR0 hamp hDu hHolder hMu
  have hRR1 : R ≤ 1 := hRR0.trans (min_le_right _ _)
  have hRroom : R ≤ r0 := hRR0.trans (min_le_left _ _)
  let T := ball y (η*R)
  have hTV : T ⊆ V := by
    intro x hx
    apply (hRoom y hy x ?_).1
    apply mem_closedBall.mpr
    exact (mem_ball.mp hx).le.trans
      ((mul_le_of_le_one_left hR.le hη1).trans hRroom)
  have hfy : f y = S y := (hGerm y (hKV hy)).self_of_nhds
  have hMap : MapsTo f T (ball (S y) (R/2048)) := by
    intro x hx
    have hh := hLip.dist_le_mul x y
    rw [hfy] at hh
    have hxy : dist x y < η*R := hx
    calc
      dist (f x) (S y) ≤ (L : ℝ)*dist x y := hh
      _ < (L : ℝ)*(η*R) := mul_lt_mul_of_pos_left hxy hLpos
      _ = R/4096 := by dsimp only [η]; field_simp
      _ < R/2048 := by linarith
  let Cu : ℝ≥0 := Real.toNNReal ((Ch : ℝ)*amp/R^(a : ℝ))
  let Mup : ℝ≥0 := Real.toNNReal ((Mu : ℝ)*amp)
  have hCu : (Cu : ℝ) = (Ch : ℝ)*amp/R^(a : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hMup : (Mup : ℝ) = (Mu : ℝ)*amp :=
    Real.coe_toNNReal _ (by positivity)
  have hCompose : HolderOnWith ((Cu*L^(a : ℝ))*B+Mup*Kd) a
      (fderiv ℝ (u ∘ f)) T :=
    holderOnWith_fderiv_comp_of_actual_bounds Cu Kd Mup B L a u f T
      (fun x hx => hDu _ (hMap hx))
      (fun x _ => hf.differentiable (by simp) x)
      (hHolder.mono (by rintro _ ⟨x,hx,rfl⟩; exact hMap hx))
      (hFDHolder.holderOnWith T) hLip.lipschitzOnWith
      (fun x hx => by simpa only [hMup] using hMu _ (hMap hx))
      (fun x _ => hBound x)
  have hG (x) (hx : x ∈ T) : (u ∘ S) =ᶠ[nhds x] (u ∘ f) := by
    filter_upwards [hGerm x (hTV hx)] with z hz
    exact congrArg u hz.symm
  have hCoeff : (((Cu*L^(a : ℝ))*B+Mup*Kd : ℝ≥0) : ℝ) ≤
      (C : ℝ)*amp/R^(a : ℝ) := by
    have hRp : 0 < R^(a : ℝ) := Real.rpow_pos_of_pos hR _
    have hRp1 : R^(a : ℝ) ≤ 1 := Real.rpow_le_one hR.le hRR1 a.coe_nonneg
    have hterm : (Mu : ℝ)*amp*(Kd : ℝ) ≤ ((Mu : ℝ)*amp*(Kd : ℝ))/R^(a : ℝ) := by
      apply (le_div_iff₀ hRp).mpr
      exact mul_le_of_le_one_right (by positivity) hRp1
    simp only [NNReal.coe_add,NNReal.coe_mul,hCu,hMup]
    dsimp only [C]
    simp only [NNReal.coe_add,NNReal.coe_mul]
    calc
      ((Ch : ℝ)*amp/R^(a : ℝ)*(L^(a : ℝ) : ℝ≥0)*B)+(Mu : ℝ)*amp*Kd ≤
          ((Ch : ℝ)*amp/R^(a : ℝ)*(L^(a : ℝ) : ℝ≥0)*B)+((Mu : ℝ)*amp*Kd)/R^(a : ℝ) :=
        by linarith only [hterm]
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · intro x hx
    exact (((hDu _ (hMap hx)).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).congr_of_eventuallyEq (hG x hx)).differentiableAt
  · apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y' hy'
    rw [(hG x hx).fderiv_eq,(hG y' hy').fderiv_eq]
    have hh : ‖fderiv ℝ (u ∘ f) x-fderiv ℝ (u ∘ f) y'‖ ≤
        ((((Cu*L^(a : ℝ))*B+Mup*Kd : ℝ≥0) : ℝ))*dist x y'^(a : ℝ) := by
      simpa only [dist_eq_norm] using hCompose.dist_le hx hy'
    apply hh.trans
    have hn : 0 ≤ (C : ℝ)*amp/R^(a : ℝ) := by positivity
    simpa only [Real.coe_toNNReal _ hn] using
      mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg dist_nonneg _)

end WeightedCalderon.CriticalRegularity
