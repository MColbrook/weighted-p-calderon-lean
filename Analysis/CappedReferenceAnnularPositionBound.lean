module

public import CappedChartWeightedPositionBounds
public import CappedChartWeightedTensorBounds
public import CappedReferencePositionPrimitive
public import CappedRelativeRadialWeight

/-! Actual reference-position derivative on a genuine positive annulus.
The real composed position derivative includes BOTH the chart-position row
and the state tensor applied to Dr. Compactness constructs the actual datum
first-jet budget. The true relative radial-weight comparison then gives
C*sigma*(mu+1)*norm(v), with C before every cap/amplitude/reference state.
Only the first log-weight jet enters the numerical position budget.
The annular input is explicit here and is separately derived by the
actual nearby-cotangent strip geometry; no boundary regularity is inferred.
Codex AI; reuse attributed exact chart/chain calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped NNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_capped_reference_annular_position_bound
    {n : ℕ} [Fact (0<n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K⊆E.target)
    (b : EuclideanSpace ℝ (Fin n)→ℝ) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (r : EuclideanSpace ℝ (Fin n)→EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ 1 r)
    (p θ B : ℝ) (hp : 1<p) (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃ C : ℝ,0<C ∧ ∀ μ ε L : ℝ,0<μ → μ≤B → 0<ε → 1≤L →
      ∀ y∈K,∀ k : Fin n,∀ t : ℝ,
      θ*μ≤‖chartGradientMap E y (r y+t • EuclideanSpace.single k 1)‖ →
      ‖chartGradientMap E y (r y+t • EuclideanSpace.single k 1)‖≤μ →
      ∀ v : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
          (yy,r yy+t • EuclideanSpace.single k 1)) y v‖≤
            C*((ε+μ^2)^((p-2)/2))*(μ+1)*‖v‖ := by
  obtain ⟨Cp,hCp,hPosition⟩ :=
    exists_actual_capped_chart_weighted_position_bound E hE hEi K hK hKt b hb p hp
  obtain ⟨α,Λ,_hα,hΛ,hTensor⟩ :=
    exists_actual_capped_chart_weighted_tensor_bounds E (hE.of_le (by norm_num))
      (hEi.of_le (by norm_num)) K hK hKt b hb.continuous hbc p hp
  obtain ⟨Br,hBr,hDatum⟩ := exists_actual_compact_C1_jet_bound K univ hK isOpen_univ
    (subset_univ K) r hr.contDiffOn
  obtain ⟨aW,CW,_haW,hCW,hWeight⟩ :=
    exists_uniform_capped_radial_weight_relative_level_bounds
      (E := EuclideanSpace ℝ (Fin n)) p θ B hθ hθ1
  let A := Cp+Λ*Br+1
  let C := A*(CW+1)
  have hA : 0<A := by dsimp only [A];positivity
  have hC : 0<C := mul_pos hA (by positivity)
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμB hε hL y hy k t hlow hupp v
  have hLp : 0<L := one_pos.trans_le hL
  let z := r y+t • EuclideanSpace.single k 1
  let q := chartGradientMap E y z
  let ρ := cappedGradientBase ε L q ^ ((p-2)/2)
  let σ := (ε+μ^2)^((p-2)/2)
  have hρ : 0<ρ := Real.rpow_pos_of_pos (cappedGradientBase_pos ε L hε hLp q) _
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hρσ : ρ≤CW*σ := (hWeight μ ε L hμ hμB hε hL q hlow hupp).2
  let J := cappedUnshiftedChartFlux E p ε L b
  have hJ := contDiffOn_cappedUnshiftedChartFlux E hE hEi p ε L hε hLp b hb
  have hmap := (hasFDerivAt_id y).prodMk
    ((hr.differentiable_one y).hasFDerivAt.add_const (t • EuclideanSpace.single k 1))
  have hd := ((hJ.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds
    ⟨hKt hy,mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt.comp y hmap
  change HasFDerivAt (fun yy => J (yy,r yy+t • EuclideanSpace.single k 1)) _ y at hd
  have heq : fderiv ℝ (fun yy => J (yy,r yy+t • EuclideanSpace.single k 1)) y v=
      fderiv ℝ J (y,z) (v,fderiv ℝ r y v) := by
    rw [hd.fderiv]
    rfl
  have hadd : (v,fderiv ℝ r y v)=(v,0)+(0,fderiv ℝ r y v) := by
    ext <;> simp
  have hsplit : fderiv ℝ J (y,z) (v,fderiv ℝ r y v)=
      fderiv ℝ J (y,z) (v,0)+cappedChartStateTensor E p ε L b y z (fderiv ℝ r y v) := by
    rw [hadd,map_add]
    rw [capped_chart_joint_state_derivative E hE hEi p ε L hε hLp b hb y z _ (hKt hy)]
  have hpos : ‖fderiv ℝ J (y,z) (v,0)‖≤Cp*ρ*μ*‖v‖ := by
    have hh := hPosition ε L hε hLp y hy z v
    have hm := mul_le_mul_of_nonneg_left hupp (mul_nonneg hCp.le hρ.le)
    have hm' := mul_le_mul_of_nonneg_right hm (norm_nonneg v)
    exact hh.trans hm'
  have hDrv : ‖fderiv ℝ r y v‖≤Br*‖v‖ :=
    ((fderiv ℝ r y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDatum y hy).2 (norm_nonneg v))
  have hstate :
      ‖cappedChartStateTensor E p ε L b y z (fderiv ℝ r y v)‖≤
        (Λ*ρ)*(Br*‖v‖) :=
    ((cappedChartStateTensor E p ε L b y z).le_opNorm _).trans
      (mul_le_mul (hTensor ε L hε hLp y hy z).1 hDrv (norm_nonneg _)
        (mul_nonneg hΛ hρ.le))
  have hnum : (Cp*μ+Λ*Br)*ρ≤C*σ*(μ+1) := by
    have hcoef : 0≤Cp*μ+Λ*Br := by positivity
    have hcoefA : Cp*μ+Λ*Br≤A*(μ+1) := by
      dsimp only [A]
      nlinarith only [hCp,hμ,mul_nonneg (mul_nonneg hΛ hBr.le) hμ.le]
    have h1 := mul_le_mul_of_nonneg_left hρσ hcoef
    have h2 := mul_le_mul_of_nonneg_right hcoefA (mul_nonneg hCW hσ.le)
    have h3 : (A*(μ+1))*(CW*σ)≤(A*(μ+1))*((CW+1)*σ) :=
      mul_le_mul_of_nonneg_left
        (by nlinarith only [hσ]) (mul_nonneg hA.le (by positivity))
    dsimp only [C]
    nlinarith only [h1,h2,h3]
  change ‖fderiv ℝ (fun yy => J (yy,r yy+t • EuclideanSpace.single k 1)) y v‖≤_
  rw [heq,hsplit]
  have hs := (norm_add_le _ _).trans (add_le_add hpos hstate)
  have hn := mul_le_mul_of_nonneg_right hnum (norm_nonneg v)
  nlinarith only [hs,hn]

end WeightedCalderon.CriticalRegularity
