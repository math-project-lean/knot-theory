import P040DG03NormalGeometry
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-! Actual small normal-first coordinate boxes in the given open tube.
Both coordinates stay inside the same original positive chart during the
base contraction. The normal coordinate is always second minus first. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open Set Filter CategoryTheory
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 P040DG03

variable (Y : TopCat.{0}) (e : Y → OpenPartialHomeomorph Y (PD04.V 4))

def boxBaseCoordinate (p : Y) (r s : ℝ) (b : PD04.V 4) : PD04.V 4 :=
  e p p + (s*r) • PD06.clamped4 b

def boxSecondCoordinate (p : Y) (r s : ℝ) (v b : PD04.V 4) : PD04.V 4 :=
  boxBaseCoordinate Y e p r s b + r • PD06.clamped4 v

structure NormalBoxGeometry (T : Set (Y × Y)) where
  radius : Y → ℝ
  radius_pos : ∀ p, 0 < radius p
  base_inside : ∀ p (s : unitInterval) b,
    boxBaseCoordinate Y e p (radius p) s b ∈ (e p).target
  second_inside : ∀ p (s : unitInterval) v b,
    boxSecondCoordinate Y e p (radius p) s v b ∈ (e p).target
  tube_inside : ∀ p (s : unitInterval) v b,
    ((e p).symm (boxBaseCoordinate Y e p (radius p) s b),
     (e p).symm (boxSecondCoordinate Y e p (radius p) s v b)) ∈ T

theorem positiveNormalBoxRadius
    (ec : ∀ p, p ∈ (e p).source)
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : ∀ p : Y, (p,p) ∈ T) (p : Y) :
    ∃ r : ℝ, 0 < r ∧
      (∀ (s : unitInterval) b, boxBaseCoordinate Y e p r s b ∈ (e p).target) ∧
      (∀ (s : unitInterval) v b, boxSecondCoordinate Y e p r s v b ∈ (e p).target) ∧
      (∀ (s : unitInterval) v b,
        ((e p).symm (boxBaseCoordinate Y e p r s b),
          (e p).symm (boxSecondCoordinate Y e p r s v b)) ∈ T) := by
  let c := e p p
  let F : PD04.V 4 × PD04.V 4 → Y × Y :=
    fun z => ((e p).symm (c + z.2), (e p).symm (c + z.2 + z.1))
  have hp : c ∈ (e p).target := (e p).map_source (ec p)
  have he : ContinuousAt (e p).symm c :=
    (e p).continuousOn_symm.continuousAt ((e p).open_target.mem_nhds hp)
  have h1 : ContinuousAt (fun z : PD04.V 4 × PD04.V 4 => c + z.2) 0 :=
    continuous_const.continuousAt.add continuous_snd.continuousAt
  have h2 : ContinuousAt (fun z : PD04.V 4 × PD04.V 4 => c + z.2 + z.1) 0 :=
    h1.add continuous_fst.continuousAt
  have hF : ContinuousAt F 0 := by
    exact (he.comp_of_eq h1 (by simp)).prodMk (he.comp_of_eq h2 (by simp))
  have hF0 : F 0 = (p,p) := by simp [F,c,(e p).left_inv (ec p)]
  have hn : {z : PD04.V 4 × PD04.V 4 |
      c + z.2 ∈ (e p).target ∧ c + z.2 + z.1 ∈ (e p).target ∧ F z ∈ T} ∈ 𝓝 0 := by
    have hn1 := h1.preimage_mem_nhds (show (e p).target ∈ 𝓝 (c+(0:PD04.V 4)) by simpa using (e p).open_target.mem_nhds hp)
    have hn2 := h2.preimage_mem_nhds (show (e p).target ∈ 𝓝 (c+(0:PD04.V 4)+0) by simpa using (e p).open_target.mem_nhds hp)
    have hn3 := hF.preimage_mem_nhds (hT.mem_nhds (hF0.symm ▸ hdiag p))
    exact inter_mem hn1 (inter_mem hn2 hn3)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨B,hB,bound⟩ := originalClamp_bounded
  let r := ε / (2*B)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hB)
  have hrB : r*B = ε/2 := by dsimp [r]; field_simp; <;> ring
  have small (s : unitInterval) (v b : PD04.V 4) :
      (r • PD06.clamped4 v, (s.val*r) • PD06.clamped4 b) ∈
        Metric.ball (0 : PD04.V 4 × PD04.V 4) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    constructor
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      calc
        r * ‖PD06.clamped4 v‖ ≤ r*B := mul_le_mul_of_nonneg_left (bound v) hr.le
        _ = ε/2 := hrB
        _ < ε := by linarith
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg s.property.1 hr.le)]
      calc
        s.val*r*‖PD06.clamped4 b‖ ≤ r*‖PD06.clamped4 b‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr.le s.property.2) (norm_nonneg _)
        _ ≤ r*B := mul_le_mul_of_nonneg_left (bound b) hr.le
        _ = ε/2 := hrB
        _ < ε := by linarith
  refine ⟨r,hr,?_,?_,?_⟩
  · intro s b
    exact (hball (small s 0 b)).1
  · intro s v b
    exact (hball (small s v b)).2.1
  · intro s v b
    exact (hball (small s v b)).2.2

def positiveNormalBoxGeometry
    (ec : ∀ p, p ∈ (e p).source)
    (T : Set (Y × Y)) (hT : IsOpen T) (hdiag : ∀ p : Y, (p,p) ∈ T) :
    NormalBoxGeometry Y e T := by
  choose r hr hb hn ht using positiveNormalBoxRadius Y e ec T hT hdiag
  exact ⟨r,hr,hb,hn,ht⟩

variable {T : Set (Y × Y)}

def NormalBoxGeometry.normalFiberGeometry
    (ec : ∀ p, p ∈ (e p).source) (G : NormalBoxGeometry Y e T) :
    NormalFiberGeometry Y e T where
  radius := G.radius
  radius_pos := G.radius_pos
  coordinate_inside p v := by
    simpa [boxSecondCoordinate,boxBaseCoordinate,normalCoordinate] using G.second_inside p 0 v 0
  tube_inside p v := by
    simpa [boxSecondCoordinate,boxBaseCoordinate,normalCoordinate,normalPoint,
      (e p).left_inv (ec p)] using G.tube_inside p 0 v 0

#print axioms positiveNormalBoxRadius
#print axioms positiveNormalBoxGeometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
