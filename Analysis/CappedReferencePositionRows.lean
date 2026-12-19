module

public import LocalReferencePositionCalculus
public import CappedChartStateDerivative

/-! Every literal spatial row of the ACTUAL capped normal reference.
The genuine Frechet chain rule splits the reference position derivative
into the actual raw chart-position row plus the state tensor applied to
Dr. Finite coordinate reconstruction identifies its exact scalar row sum.
No reference derivative, numerical estimate or native row certificate is
supplied. This bridges the raw strip curl to the actual native load.
Codex AI; attributed true target/joint calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false

theorem actual_capped_reference_position_coordinate_split {n : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hr : ContDiff ℝ ∞ r)
    (k : Fin n) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ E.target)
    (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r k) (y,s) (v,0)) i=
      (fderiv ℝ (cappedUnshiftedChartFlux E p ε L b)
        (y,r y+s • EuclideanSpace.single k 1) (v,0)) i+
        ∑ j,(cappedChartStateTensor E p ε L b y
          (r y+s • EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) i*
            (fderiv ℝ r y v) j := by
  let J := cappedUnshiftedChartFlux E p ε L b
  let z := r y+s • EuclideanSpace.single k 1
  have hJ := contDiffOn_infty_cappedUnshiftedChartFlux E hE hEi p ε L hε hL b hb
  have hmap := (hasFDerivAt_id y).prodMk
    ((hr.differentiable (by simp) y).hasFDerivAt.add_const (s • EuclideanSpace.single k 1))
  have hd := ((hJ.contDiffAt ((E.open_target.prod isOpen_univ).mem_nhds
    ⟨hy,mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt.comp y hmap
  change HasFDerivAt (fun yy => J (yy,r yy+s • EuclideanSpace.single k 1)) _ y at hd
  have heq : fderiv ℝ (fun yy => J (yy,r yy+s • EuclideanSpace.single k 1)) y v=
      fderiv ℝ J (y,z) (v,fderiv ℝ r y v) := by
    rw [hd.fderiv]
    rfl
  rw [fderiv_actual_capped_normal_reference_position E hE hEi p ε L hε hL b hb r hr k y hy s v]
  rw [heq]
  rw [joint_fderiv_coordinate_split]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [capped_chart_joint_state_entry E (hE.of_le (by simp)) (hEi.of_le (by simp))
    p ε L hε hL b hb y z hy]

end WeightedCalderon.CriticalRegularity
