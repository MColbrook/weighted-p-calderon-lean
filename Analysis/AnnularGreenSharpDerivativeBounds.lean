module
public import NativeGreenDerivativePower
public import AnnularGreenDistanceBound
public import AnnularGreenProductSolution
public import Proof.CalderonN.RescaledProductJets
public import Proof.CalderonN.ProductAffineChart
/-! Sharp ordinary derivative rates for actual n>=3 annular Green functions.
The original derivatives obey C/dist(x,y)^(n-2+k), with C chosen before every
point and k<=j. Actual local distance estimates and compact elliptic interior
estimates are reused (OpenAICalderon BSD-3-Clause); no derivative certificate.
Codex AI, using attributed Mathlib real calculus and order proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Filter CalderonN WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => X n

theorem exists_Green_sharp_derivative_bounds_all_orders
    (hn : 3≤n) {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E)∈Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : E × E → ℝ} (hG : AnnularGreenGerm Ω g G) :
    ∃ ρ : ℝ,0<ρ ∧ closedBall (0 : E) ρ ⊆ Ω ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ∀ x∈closedBall (0 : E) ρ,∀ y∈closedBall (0 : E) ρ,x≠y →
          ∀ k≤j,‖iteratedFDeriv ℝ k G (x,y)‖≤C/dist x y^((n-2)+k) := by
  obtain ⟨r0,C0,hr0,hC0,hDistance⟩ :=
    exists_Green_distance_bound hn hΩ h0 hg hG
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  let ρ := min 1 (min (r0/2) (R/2))
  have hρ : 0<ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ≤1 := min_le_left _ _
  have hρr : ρ≤r0/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ≤R/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hρ,?_,?_⟩
  · intro x hx
    apply hBall
    rw [mem_ball_zero_iff]
    have hxρ := mem_closedBall_zero_iff.mp hx
    linarith
  · intro j
    obtain ⟨L,hL,hJet⟩ := exists_uniform_rescaled_product_jets hg hg ρ (1/2) j
    have hgΩ : SmoothMetric Ω g :=
      ⟨fun i j => (hg.1 i j).mono (subset_univ Ω),fun x _ => hg.2 x (mem_univ x)⟩
    have hF : ProductSolutionOn (dilatedMetric g 1) (dilatedMetric g 1)
        (OffDiagonal Ω) G := by
      have hgm : dilatedMetric g (1 : ℝ) = g := by
        funext x i j
        change g ((1 : ℝ) • x) i j = g x i j
        rw [one_smul]
      rw [hgm]
      exact hG.productSolution hΩ hgΩ
    refine ⟨(8 : ℝ)^j*(L*C0*(2 : ℝ)^(n-2)),by positivity,?_⟩
    intro x hx y hy hxy k hk
    have hxρ := mem_closedBall_zero_iff.mp hx
    have hyρ := mem_closedBall_zero_iff.mp hy
    let d := dist x y
    have hd : 0<d := dist_pos.mpr hxy
    have hdρ : d≤2*ρ := by
      have ht : dist x y≤‖x‖+‖y‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le x y
      linarith
    let s := d/8
    have hs : 0<s := by dsimp only [s]; positivity
    have hsHalf : s≤1/2 := by dsimp only [s]; linarith
    let f := separateAffineChart x y s
    let W := ball (0 : E) 2 ×ˢ ball (0 : E) 2
    have hSmall (v : E) (hv : v∈ball (0 : E) 2) : ‖s • v‖≤2*s := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hv).le hs.le).trans_eq (by ring)
    have hRoom (q : E × E) (hq : q∈W) :
        ‖(f q).1‖≤3*ρ/2 ∧ ‖(f q).2‖≤3*ρ/2 ∧ d/2≤dist (f q).1 (f q).2 := by
      have hu := hSmall q.1 hq.1
      have hv := hSmall q.2 hq.2
      have hnx := norm_add_le x (s • q.1)
      have hny := norm_add_le y (s • q.2)
      have hdx : dist x (x+s • q.1)≤2*s := by
        rw [dist_eq_norm,show x-(x+s • q.1)=-(s • q.1) by abel,norm_neg]
        exact hu
      have hdy : dist (y+s • q.2) y≤2*s := by
        rw [dist_eq_norm,show y+s • q.2-y=s • q.2 by abel]
        exact hv
      have htri := dist_triangle x (x+s • q.1) y
      have htri2 := dist_triangle (x+s • q.1) (y+s • q.2) y
      change ‖x+s • q.1‖≤3*ρ/2 ∧ ‖y+s • q.2‖≤3*ρ/2 ∧
        d/2≤dist (x+s • q.1) (y+s • q.2)
      dsimp only [s] at hu hv hdx hdy
      exact ⟨by linarith,by linarith,by dsimp only [d] at *; linarith⟩
    have hMap : MapsTo f W (OffDiagonal Ω) := by
      intro q hq
      obtain ⟨h1,h2,h3⟩ := hRoom q hq
      refine ⟨hBall ?_,hBall ?_,dist_pos.mp ((by positivity : 0<d/2).trans_le h3)⟩
      · rw [mem_ball_zero_iff]
        linarith
      · rw [mem_ball_zero_iff]
        linarith
    let M := C0*(d/2)^(2-(n : ℝ))
    have hM : 0≤M := by positivity
    have hBound (q : E × E) (hq : q∈W) : |1*G (f q)|≤M := by
      obtain ⟨h1,h2,h3⟩ := hRoom q hq
      rw [one_mul]
      have hpD : 0<dist (f q).1 (f q).2 := (by positivity : 0<d/2).trans_le h3
      have hexp : 2-(n : ℝ)≤0 := by exact_mod_cast (show (2 : ℤ)-(n : ℤ)≤0 by omega)
      exact (hDistance _ (mem_closedBall_zero_iff.mpr (by linarith))
        _ (mem_closedBall_zero_iff.mpr (by linarith)) (dist_pos.mp hpD)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity : 0<d/2) h3 hexp) hC0)
    obtain ⟨H,hH,he,hD⟩ := hJet 1 (by norm_num) x hx y hy s ⟨hs.le,hsHalf⟩
      1 (isOpen_offDiagonal hΩ) hMap hF M hM hBound
    have he' : H =ᶠ[𝓝 0] fun q : E × E => G ((x,y)+s • q) := by
      filter_upwards [he] with q hq
      have hpair : (x,y)+s • q=(x+s • q.1,y+s • q.2) := rfl
      rw [hpair]
      simpa only [one_mul,separateAffineChart,affineChartMap] using hq
    have hNative := native_iteratedFDeriv_bound_of_affine_germ _ H hH (x,y) s hs
      he' k (L*M) (mul_nonneg hL hM) (fun i hi => hD i (hi.trans hk)) k le_rfl
    have hInv : (1 : ℝ) ≤ s⁻¹ := by
      rw [inv_eq_one_div,le_div_iff₀ hs]
      linarith
    rw [abs_of_pos (inv_pos.mpr hs),max_eq_right hInv] at hNative
    exact hNative.trans
      (green_derivative_room_power_bound n (by omega) j k hk d L C0 hd hL hC0)


theorem exists_Green_sharp_derivative_bounds
    (hn : 3≤n) {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E)∈Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : E × E → ℝ} (hG : AnnularGreenGerm Ω g G) (j : ℕ) :
    ∃ ρ C : ℝ,0<ρ ∧ 0≤C ∧ closedBall (0 : E) ρ ⊆ Ω ∧
      ∀ x∈closedBall (0 : E) ρ,∀ y∈closedBall (0 : E) ρ,x≠y →
        ∀ k≤j,‖iteratedFDeriv ℝ k G (x,y)‖≤C/dist x y^((n-2)+k) := by
  obtain ⟨ρ,hρ,hBall,hAll⟩ :=
    exists_Green_sharp_derivative_bounds_all_orders hn hΩ h0 hg hG
  obtain ⟨C,hC,hBound⟩ := hAll j
  exact ⟨ρ,C,hρ,hC,hBall,hBound⟩

end WeightedCalderon.GreenSource
