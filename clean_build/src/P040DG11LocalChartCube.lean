import P040DG11PositiveSquarePoint

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open Set Function Filter Metric CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap PD04 P040SigmaModel TE03.PureAW

/-- The positive local class in one actual chart. This pointwise form
does not require charts at boundary points of a proper source. -/
def chartPointClass {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (μ : integralLocalHomology k (0:E)) : PD05.supportH k ({p} : Set X) :=
  (integerToRationalRelativeH ({p}ᶜ) k).hom
    ((PD05.actualPhysicalChartNormalizingIso k e p hp).inv.hom μ)

theorem positive_parametrization_rational_at {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (dimension : Module.finrank ℝ E = k)
    (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (f : C(E,X)) (hf : MapsTo f ({(0:E)}ᶜ) ({p}ᶜ))
    (U : Set E) (Uopen : IsOpen U) (zU : (0:E) ∈ U)
    (inside : ∀ v ∈ U, f v ∈ e.source)
    (L : E ≃L[ℝ] E) (positive : 0 < LinearMap.det L.toLinearMap)
    (coordinates : ∀ v ∈ U, e (f v) - e p = L v)
    (μ : integralLocalHomology k (0:E)) :
    Coefficient.supportMap coeff k ({(0:E)} : Set E) ({p} : Set X) f hf
      ((integerToRationalRelativeH ({(0:E)}ᶜ) k).hom μ) =
      chartPointClass k e p hp μ := by
  exact (DG01.actual_integral_pair_map_readback f hf k μ).trans
    (congrArg (integerToRationalRelativeH ({p}ᶜ) k).hom
      (positive_parametrization_integral k dimension e p hp f hf U Uopen zU
        inside L positive coordinates μ))

variable {X : TopCat.{0}} [T2Space X]
variable (e : OpenPartialHomeomorph X (V 2)) (p : X) (hp : p ∈ e.source)

include hp in
theorem localPlaneRadius_exists : ∃ r : ℝ, 0 < r ∧ ∀ v : V 2, e p + r • clamped2 v ∈ e.target := by
  have hn : {z : V 2 | e p + z ∈ e.target} ∈ 𝓝 0 := by
    exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨B,hB,bound⟩ := originalPlaneClamp_bounded
  let r := ε / (2*B)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hB)
  have hrB : r*B = ε/2 := by dsimp [r]; field_simp; <;> ring
  refine ⟨r,hr,fun v => hball ?_⟩
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  calc
    r * ‖clamped2 v‖ ≤ r*B := mul_le_mul_of_nonneg_left (bound v) hr.le
    _ = ε/2 := hrB
    _ < ε := by linarith

def localPlaneRadius : ℝ := Classical.choose (localPlaneRadius_exists e p hp)
theorem localPlaneRadius_pos : 0 < localPlaneRadius e p hp :=
  (Classical.choose_spec (localPlaneRadius_exists e p hp)).1
theorem localPlaneRadius_inside (v : V 2) : e p + localPlaneRadius e p hp • clamped2 v ∈ e.target :=
  (Classical.choose_spec (localPlaneRadius_exists e p hp)).2 v

def localPlaneParam : C(V 2,X) where
  toFun v := e.symm (e p + localPlaneRadius e p hp • clamped2 v)
  continuous_toFun := by
    apply e.symm.continuousOn.comp_continuous
    · fun_prop
    · exact localPlaneRadius_inside e p hp

theorem localPlaneParam_inside (v : V 2) : localPlaneParam e p hp v ∈ e.source :=
  e.map_target (localPlaneRadius_inside e p hp v)

theorem localPlaneParam_coordinates (v : V 2) :
    e (localPlaneParam e p hp v) = e p + localPlaneRadius e p hp • clamped2 v :=
  e.right_inv (localPlaneRadius_inside e p hp v)

theorem localPlaneParam_avoids : MapsTo (localPlaneParam e p hp) ({(0:V 2)}ᶜ) ({p}ᶜ) := by
  intro v hv he
  have h := localPlaneParam_coordinates e p hp v
  rw [he] at h
  have hz : localPlaneRadius e p hp • clamped2 v = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  exact hv ((clamped2_eq_zero_iff v).mp
    ((smul_eq_zero.mp hz).resolve_left (ne_of_gt (localPlaneRadius_pos e p hp))))

theorem localPlaneParam_positive :
    Coefficient.supportMap coeff 2 {(0:V 2)} {p} (localPlaneParam e p hp) (localPlaneParam_avoids e p hp)
      P040SigmaModel.modelTwoCubeClass = chartPointClass 2 e p hp literalPlaneTwo := by
  rw [←literalPlane_rational_model]
  obtain ⟨U,hU,ho,h0⟩ := _root_.mem_nhds_iff.mp clamped2_eventually_id
  apply positive_parametrization_rational_at 2 (by simp [V]) e p hp
    (localPlaneParam e p hp) (localPlaneParam_avoids e p hp) U ho h0
    (fun v _ => localPlaneParam_inside e p hp v)
    (baseScaleLinear (localPlaneRadius e p hp) (localPlaneRadius_pos e p hp)) _ _
  · change 0 < (baseScaleLinear (localPlaneRadius e p hp) (localPlaneRadius_pos e p hp)).toContinuousLinearMap.det
    rw [baseScaleLinear_coe]
    exact baseScaleDerivative_det_pos _ (localPlaneRadius_pos e p hp)
  · intro v hv
    rw [localPlaneParam_coordinates,baseScaleLinear_read,hU hv]
    abel

def localPlaneCube : (awQChains X).X 2 :=
  ((originalChainPush (TopCat.ofHom (localPlaneParam e p hp))).f 2).hom (P040DG05.cubeQ 2)

theorem localPlaneCube_closed :
    (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom (localPlaneCube (X:=X) e p hp)) = 0 :=
  relative_push_closed _ _ (TopCat.ofHom (localPlaneParam e p hp))
    (localPlaneParam_avoids e p hp) 1 (P040DG05.cubeQ 2) modelTwoCube_closed

theorem localPlaneCube_positive :
    quotientCycleClass X ({p}ᶜ) 1 (localPlaneCube (X:=X) e p hp) (localPlaneCube_closed (X:=X) e p hp) =
      chartPointClass 2 e p hp literalPlaneTwo := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (localPlaneParam e p hp))
    (localPlaneParam_avoids e p hp) 1 (P040DG05.cubeQ 2) modelTwoCube_closed
  exact h.symm.trans (localPlaneParam_positive e p hp)

#print axioms localPlaneCube_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
