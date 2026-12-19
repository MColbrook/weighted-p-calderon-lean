module
public import NativeAffineGreenJetBounds
public import AnnularGreenDistanceBound
public import AnnularGreenProductSolution
public import Proof.CalderonN.RescaledProductJets
public import Proof.CalderonN.ProductAffineChart

/-! Genuine ordinary all-order derivative bounds for rescaled annular Green
functions on arbitrary bounded positive-separation sets, n>=3. Compact uniform
elliptic interior estimates and the DERIVED distance bound give the estimates;
inverse affine germs identify the ORIGINAL total derivatives. No derivative,
range, source or uniform-bound certificate is assumed. Reuses pinned
OpenAICalderon RescaledProductJets (BSD-3-Clause) and Mathlib derivative,
compactness and norm calculus (Apache-2.0). AI assembly: Codex AI. -/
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

theorem exists_eventually_dilatedGreen_derivative_bounds
    (hn : 3≤n) {Ω : Set E} (hΩ : IsOpen Ω) (h0 : (0 : E)∈Ω)
    {g : MetricField n} (hg : SmoothMetric univ g)
    {G : E × E → ℝ} (hG : AnnularGreenGerm Ω g G)
    (B δ : ℝ) (hδ : 0<δ) (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ lam in 𝓝 (0 : ℝ),0<lam →
      ∀ x∈closedBall (0 : E) B,∀ y∈closedBall (0 : E) B,
        δ≤dist x y → ∀ k≤j,‖iteratedFDeriv ℝ k (dilatedGreen G lam) (x,y)‖≤C := by
  let A := max B 0+1
  let s := min (1/2 : ℝ) (δ/8)
  have hs : 0<s := lt_min (by norm_num) (by positivity)
  have hsHalf : s≤1/2 := min_le_left _ _
  have hsδ : 4*s≤δ/2 := by
    have hh : s≤δ/8 := min_le_right _ _
    linarith
  obtain ⟨C0,hC0,hDistance⟩ := exists_eventually_dilatedGreen_distance_bound hn hΩ h0 hg hG
  obtain ⟨L,hL,hJet⟩ := exists_uniform_rescaled_product_jets hg hg A (1/2) j
  let M := C0*(δ/2)^(2-(n : ℝ))
  have hM : 0≤M := by positivity
  have hChart : ∀ᶠ lam in 𝓝 (0 : ℝ),
      ∀ x∈closedBall (0 : E) (A+1),lam • x∈Ω := by
    apply (isCompact_closedBall (0 : E) (A+1)).eventually_forall_of_forall_eventually
    intro x _
    have ht : ContinuousAt (fun q : ℝ × E => q.1 • q.2) (0,x) :=
      (continuous_fst.smul continuous_snd).continuousAt
    exact ht.preimage_mem_nhds (by simpa only [zero_smul] using hΩ.mem_nhds h0)
  have hNear : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  refine ⟨(max 1 |s⁻¹|)^j*(L*M),by positivity,?_⟩
  filter_upwards [hChart,hNear,hDistance (A+1)] with lam hChart hLam hLow hpos
  intro x hx y hy hSep
  have hxA : ‖x‖≤A := (mem_closedBall_zero_iff.mp hx).trans (by dsimp [A]; linarith [le_max_left B 0])
  have hyA : ‖y‖≤A := (mem_closedBall_zero_iff.mp hy).trans (by dsimp [A]; linarith [le_max_left B 0])
  let f := separateAffineChart x y s
  let W := ball (0 : E) 2 ×ˢ ball (0 : E) 2
  have hSmall (v : E) (hv : v∈ball (0 : E) 2) : ‖s • v‖≤2*s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hv).le hs.le).trans_eq (by ring)
  have hRoom (q : E × E) (hq : q∈W) :
      ‖(f q).1‖≤A+1 ∧ ‖(f q).2‖≤A+1 ∧ δ/2≤dist (f q).1 (f q).2 := by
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
    change ‖x+s • q.1‖≤A+1 ∧ ‖y+s • q.2‖≤A+1 ∧ δ/2≤dist (x+s • q.1) (y+s • q.2)
    exact ⟨by linarith,by linarith,by linarith⟩
  let T : Set E := {z | lam • z∈Ω}
  have hT : IsOpen T := hΩ.preimage (lam • ContinuousLinearMap.id ℝ E).continuous
  have hgDil : SmoothMetric univ (dilatedMetric g lam) := by
    simpa only [Set.mem_univ,Set.ofPred_true] using smoothMetric_dilated hg lam
  have hMetric : SmoothMetric T (dilatedMetric g lam) :=
    ⟨fun i j => (hgDil.1 i j).mono (subset_univ T),
      fun x _ => hgDil.2 x (mem_univ x)⟩
  have hgΩ : SmoothMetric Ω g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ Ω),fun x _ => hg.2 x (mem_univ x)⟩
  have hF := (hG.dilated (by omega : 2≤n) hΩ
    hgΩ hpos).productSolution hT hMetric
  have hMap : MapsTo f W (OffDiagonal T) := by
    intro q hq
    obtain ⟨h1,h2,h3⟩ := hRoom q hq
    exact ⟨hChart _ (mem_closedBall_zero_iff.mpr h1),
      hChart _ (mem_closedBall_zero_iff.mpr h2),dist_pos.mp ((by positivity : 0<δ/2).trans_le h3)⟩
  have hBound (q : E × E) (hq : q∈W) : |1*dilatedGreen G lam (f q)|≤M := by
    obtain ⟨h1,h2,h3⟩ := hRoom q hq
    rw [one_mul]
    have hpD : 0<dist (f q).1 (f q).2 := (by positivity : 0<δ/2).trans_le h3
    have hexp : 2-(n : ℝ)≤0 := by exact_mod_cast (show (2 : ℤ)-(n : ℤ)≤0 by omega)
    exact (hLow hpos _ (mem_closedBall_zero_iff.mpr h1) _
      (mem_closedBall_zero_iff.mpr h2) (dist_pos.mp hpD)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0<δ/2) h3 hexp) hC0)
  obtain ⟨H,hH,he,hD⟩ := hJet lam hLam x (mem_closedBall_zero_iff.mpr hxA)
    y (mem_closedBall_zero_iff.mpr hyA) s ⟨hs.le,hsHalf⟩ 1 (isOpen_offDiagonal hT)
    hMap hF M hM hBound
  have he' : H =ᶠ[𝓝 0] fun q : E × E => dilatedGreen G lam ((x,y)+s • q) := by
    filter_upwards [he] with q hq
    have hpair : (x,y)+s • q=(x+s • q.1,y+s • q.2) := rfl
    rw [hpair]
    simpa only [one_mul,separateAffineChart,affineChartMap] using hq
  exact native_iteratedFDeriv_bound_of_affine_germ _ H hH (x,y) s hs he' j (L*M)
    (mul_nonneg hL hM) hD

end WeightedCalderon.GreenSource
