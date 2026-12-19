module
public import NativeShiftedGreenJets
public import NativeGreenDerivativePower
public import AnnularGreenProductSolution
public import Proof.CalderonN.RescaledProductJets
public import Proof.CalderonN.ProductAffineChart
/-! INTERNAL bridge from a proved bounded logarithmic regular part to sharp
positive-order derivatives. This does not prove or assume that bound at the
eventual original-native endpoint: the separate parametrix construction must
supply it. Subtracting a constant on each genuine affine room removes the log
factor for all k>=1. Pinned OpenAICalderon compact elliptic estimates
(BSD-3-Clause), Mathlib calculus/log/order proofs (Apache-2.0), and Root's
previous checked affine-room arguments are reused. AI assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Filter CalderonN WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => X 2

theorem planar_log_regular_part_implies_sharp_derivatives
    {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E)∈Ω)
    {g : MetricField 2} (hg : SmoothMetric univ g)
    {G : E × E → ℝ} (hG : AnnularGreenGerm Ω g G)
    (r0 C0 : ℝ) (hr0 : 0<r0) (hC0 : 0≤C0)
    (hLog : ∀ x∈closedBall (0 : E) r0,∀ y∈closedBall (0 : E) r0,x≠y →
      |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)|≤C0) :
    ∃ ρ : ℝ,0<ρ ∧ closedBall (0 : E) ρ ⊆ Ω ∧
      ∀ j : ℕ,∃ C : ℝ,0≤C ∧
        ∀ x∈closedBall (0 : E) ρ,∀ y∈closedBall (0 : E) ρ,x≠y →
          ∀ k : ℕ,0<k → k≤j → ‖iteratedFDeriv ℝ k G (x,y)‖≤C/dist x y^k := by
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  let ρ := min 1 (min (r0/2) (R/2))
  have hρ : 0<ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ1 : ρ≤1 := min_le_left _ _
  have hρr : ρ≤r0/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ≤R/2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := (2*Real.pi)⁻¹
  have ha : 0≤a := by dsimp [a]; positivity
  let M := C0+a*Real.log 2
  have hM : 0≤M := add_nonneg hC0 (mul_nonneg ha (Real.log_nonneg (by norm_num)))
  have hgΩ : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ Ω),fun x _ => hg.2 x (mem_univ x)⟩
  have hF : ProductSolutionOn (dilatedMetric g 1) (dilatedMetric g 1)
      (OffDiagonal Ω) G := by
    have hgm : dilatedMetric g (1 : ℝ)=g := by
      funext x i j
      change g ((1 : ℝ) • x) i j=g x i j
      rw [one_smul]
    rw [hgm]
    exact hG.productSolution hΩ hgΩ
  refine ⟨ρ,hρ,?_,?_⟩
  · intro x hx
    apply hBall
    rw [mem_ball_zero_iff]
    have hxρ := mem_closedBall_zero_iff.mp hx
    linarith
  · intro j
    obtain ⟨L,hL,hJet⟩ := exists_uniform_rescaled_product_jets hg hg ρ (1/2) j
    refine ⟨(8 : ℝ)^j*(L*M),by positivity,?_⟩
    intro x hx y hy hxy k hkpos hk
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
        ‖(f q).1‖≤3*ρ/2 ∧ ‖(f q).2‖≤3*ρ/2 ∧
          d/2≤dist (f q).1 (f q).2 ∧ dist (f q).1 (f q).2≤2*d := by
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
      have hdx' : dist (x+s • q.1) x≤2*s := by simpa only [dist_comm] using hdx
      have hdy' : dist y (y+s • q.2)≤2*s := by simpa only [dist_comm] using hdy
      have htri : d≤dist x (x+s • q.1)+dist (x+s • q.1) (y+s • q.2)+dist (y+s • q.2) y :=
        dist_triangle4 x (x+s • q.1) (y+s • q.2) y
      have htriU : dist (x+s • q.1) (y+s • q.2)≤dist (x+s • q.1) x+d+dist y (y+s • q.2) :=
        dist_triangle4 (x+s • q.1) x y (y+s • q.2)
      change ‖x+s • q.1‖≤3*ρ/2 ∧ ‖y+s • q.2‖≤3*ρ/2 ∧
        d/2≤dist (x+s • q.1) (y+s • q.2) ∧ dist (x+s • q.1) (y+s • q.2)≤2*d
      dsimp only [s] at hu hv hdx hdy hdx' hdy'
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have hMap : MapsTo f W (OffDiagonal Ω) := by
      intro q hq
      obtain ⟨h1,h2,h3,h4⟩ := hRoom q hq
      refine ⟨hBall ?_,hBall ?_,dist_pos.mp ((by positivity : 0<d/2).trans_le h3)⟩
      · rw [mem_ball_zero_iff];linarith
      · rw [mem_ball_zero_iff];linarith
    let c := a*Real.log d
    let F : E × E → ℝ := fun z => G z+c
    have hShift : ProductSolutionOn (dilatedMetric g 1) (dilatedMetric g 1)
        (OffDiagonal Ω) F := native_productSolution_add_const hF c
    have hBound (q : E × E) (hq : q∈W) : |1*F (f q)|≤M := by
      obtain ⟨h1,h2,h3,h4⟩ := hRoom q hq
      have hpD : 0<dist (f q).1 (f q).2 := (by positivity : 0<d/2).trans_le h3
      have hx0 : (f q).1∈closedBall (0 : E) r0 :=
        mem_closedBall_zero_iff.mpr (by linarith)
      have hy0 : (f q).2∈closedBall (0 : E) r0 :=
        mem_closedBall_zero_iff.mpr (by linarith)
      have hBase : |G (f q)+a*Real.log (dist (f q).1 (f q).2)|≤C0 :=
        hLog (f q).1 hx0 (f q).2 hy0 (dist_pos.mp hpD)
      have hRatio := native_log_distance_ratio_bound d (dist (f q).1 (f q).2) hd hpD h3 h4
      have hRound : |a*(Real.log d-Real.log (dist (f q).1 (f q).2))|≤a*Real.log 2 := by
        rw [abs_mul,abs_of_nonneg ha,abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hRatio ha
      have hEq : 1*F (f q)=(G (f q)+a*Real.log (dist (f q).1 (f q).2))+
          a*(Real.log d-Real.log (dist (f q).1 (f q).2)) := by
        dsimp only [F,c]
        ring
      rw [hEq]
      exact (abs_add_le _ _).trans (add_le_add hBase hRound)
    obtain ⟨H,hH,he,hD⟩ := hJet 1 (by norm_num) x hx y hy s ⟨hs.le,hsHalf⟩
      1 (isOpen_offDiagonal hΩ) hMap hShift M hM hBound
    have he' : H =ᶠ[𝓝 0] fun q : E × E => G ((x,y)+s • q)+c := by
      filter_upwards [he] with q hq
      have hpair : (x,y)+s • q=(x+s • q.1,y+s • q.2) := rfl
      rw [hpair]
      simpa only [one_mul,F,separateAffineChart,affineChartMap] using hq
    have hDer := native_iteratedFDeriv_of_shifted_affine_germ G H hH
      (x,y) s hs c he' k (Nat.ne_of_gt hkpos)
    rw [hDer,norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos (inv_pos.mpr hs)]
    have hPow := green_derivative_room_power_bound 2 (by norm_num) j k hk d L M hd hL hM
    have hFinal : (s⁻¹)^k*(L*M)≤(8 : ℝ)^j*(L*M)/d^k := by
      simpa only [Nat.reduceSub,Nat.cast_ofNat,sub_self,Real.rpow_zero,pow_zero,mul_one,zero_add] using hPow
    exact (mul_le_mul_of_nonneg_left (hD k hk) (by positivity)).trans hFinal

end WeightedCalderon.GreenSource
