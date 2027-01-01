import Chart872Speed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
  (j : OpenPartialHomeomorph (Coord 4) M)
  (hj : ContMDiffOn 𝓘(ℝ,Coord 4) I 1 j j.source)
local notation "T₇" => fun y => tensorMatrix (chart872Tensor I G j y)
include hj
theorem chart872_unit_push (O : Set (Coord 4)) (sub : O ⊆ j.source)
    {a b : Coord 4} {l : ℝ} (h : Unit866Length T₇ O a b l) :
    ambientPathLength I G (j '' O) (j a) (j b) l := by
  induction h with
  | seg X reg ins =>
    have sm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        ContMDiffAt 𝓘(ℝ,ℝ) I 1 (j ∘ X) t :=
      (hj.contMDiffAt (j.open_source.mem_nhds (sub (ins ht)))).comp t
        (contMDiffAt_iff_contDiffAt.mpr (reg t ht))
    have path := ambientPathLength.leg (I:=I) (G:=G) (j ∘ X) sm
      (show MapsTo (j ∘ X) (Icc (0:ℝ) 1) (j '' O) from fun t ht => ⟨X t,ins ht,rfl⟩)
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed I G (j ∘ X) t) = pathLength T₇ X 0 1 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      exact chart872_curve_speed I G j hj X t ((reg t ht').differentiableAt (by simp)) (sub (ins ht'))
    exact eq ▸ path
  | join _ _ ih kh => exact .join ih kh

theorem chart872_unit_pull
    (hi : ContMDiffOn I 𝓘(ℝ,Coord 4) 1 j.symm j.target)
    (O : Set (Coord 4)) (sub : O ⊆ j.source) {a b : M} {l : ℝ}
    (h : ambientPathLength I G (j '' O) a b l) :
    Unit866Length T₇ O (j.symm a) (j.symm b) l := by
  induction h with
  | leg Y sm ins =>
    have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Y t ∈ j.target := by
      obtain ⟨z,hz,eq⟩ := ins ht
      exact eq ▸ j.map_source (sub hz)
    let X := j.symm ∘ Y
    have reg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 X t :=
      contMDiffAt_iff_contDiffAt.mp
        ((hi.contMDiffAt (j.open_target.mem_nhds (mem t ht))).comp t (sm t ht))
    have inp : MapsTo X (Icc (0:ℝ) 1) O := by
      intro t ht
      obtain ⟨z,hz,eq⟩ := ins ht
      change j.symm (Y t) ∈ O
      rw [←eq,j.left_inv (sub hz)]
      exact hz
    have germ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (j ∘ X) =ᶠ[𝓝 t] Y :=
      (sm t ht).continuousAt.tendsto.eventually (j.eventually_right_inverse (mem t ht))
    have eq : pathLength T₇ X 0 1 = ∫ t in (0:ℝ)..1,ambientSpeed I G Y t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      have speed := chart872_curve_speed I G j hj X t
        ((reg t ht').differentiableAt (by simp)) (sub (inp ht'))
      have ee := germ t ht'
      have hd := ee.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I)
      let K := fun (q : M) (L : ℝ →L[ℝ] E) => G q (L 1) (L 1)
      have same : ambientSpeed I G (j ∘ X) t = ambientSpeed I G Y t :=
        congrArg Real.sqrt (congrArg₂ K ee.eq_of_nhds hd)
      exact speed.symm.trans same
    exact eq ▸ Unit866Length.seg X reg inp
  | join _ _ ih kh => exact .join ih kh

theorem chart872_all_unit_costs
    (hi : ContMDiffOn I 𝓘(ℝ,Coord 4) 1 j.symm j.target)
    (O : Set (Coord 4)) (sub : O ⊆ j.source)
    (a b : Coord 4) (ha : a ∈ O) (hb : b ∈ O) (l : ℝ) :
    Unit866Length T₇ O a b l ↔ ambientPathLength I G (j '' O) (j a) (j b) l := by
  constructor
  · exact chart872_unit_push I G j hj O sub
  · intro h
    have h' := chart872_unit_pull I G j hj hi O sub h
    rwa [j.left_inv (sub ha),j.left_inv (sub hb)] at h'
#print axioms chart872_all_unit_costs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
