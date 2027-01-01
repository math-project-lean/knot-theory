import CT01NativeCirclePhaseSectors
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function AlgebraicTopology Topology
open scoped unitInterval TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.Geometry KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization KnotHolonomy.Topology.FiniteMultigraphTreeCover
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Topology.CircleFundamentalGroup KnotHolonomy.Topology.SingularPathOpcycles
open KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology
open CT01NativeCirclePhaseSectors

abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := homology rationalCoefficient X n

/-- Every point of the literal endpoint quotient is joined to its one actual vertex. -/
theorem actualGraphPathConnected : PathConnectedSpace Graph := by
  letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜:=ℝ) 0 1).isPathConnected ⟨0,by simp⟩)
  have j (p : Graph) : Joined graphBase p := by
    obtain ⟨a,rfl⟩ := (isQuotientMap_quotientMap source target).surjective p
    rcases a with v| ⟨e,t⟩
    · cases v
      exact Joined.refl _
    · have h := (PathConnectedSpace.joined (0:unitInterval) t).map (edgeMap source target e).continuous
      rw [edgeMap_zero] at h
      exact h
  exact ⟨⟨graphBase⟩,fun p q => (j p).symm.trans (j q)⟩

theorem actual_two_band_graph_above_one (n : ℕ) (hn : 2 ≤ n) :
    IsZero (H Graph n) := by
  let T := bouquetTree
  letI : ContractibleSpace (CutTreeSet source target T) := cutTree_contractible source target T PUnit.unit
  have hU : IsZero (H (CutTreeSet source target T) n) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
      (TopCat.of (CutTreeSet source target T)) (by omega)
  have hV := middle_homology_isZero rationalCoefficient source target T n (by omega)
  have hI := intersection_homology_isZero rationalCoefficient source target T (n-1) (by omega)
  have hex := TopCat.mayerVietoris_exact₃ (X := TopCat.of Graph)
    (U := CutTreeSet source target T) (V := MiddleSet source target T) rationalCoefficient
    (isOpen_cutTree source target T) (isOpen_middle source target T) (cut_middle_cover source target T)
    n (n-1) (by omega)
  apply hex.isZero_X₂
  · apply biprod.hom_ext'
    · exact hU.eq_of_src _ _
    · exact hV.eq_of_src _ _
  · exact hI.eq_of_tgt _ _

private def phaseClock : C(unitInterval,Circle) :=
  (phase 1).comp ⟨Subtype.val,continuous_subtype_val⟩

private theorem phaseClock_zero : phaseClock 0 = 1 := by
  change Circle.exp (2*Real.pi/1*0) = _
  rw [mul_zero,Circle.exp_zero]

private theorem phaseClock_one : phaseClock 1 = 1 := by
  change Circle.exp (2*Real.pi/1*1) = _
  rw [div_one,mul_one,Circle.exp_two_pi]

private theorem phaseClock_surj : Surjective phaseClock := by
  intro z
  obtain ⟨r,hr,e⟩ := phase_surj_period 1 (by norm_num) 0 z
  exact ⟨⟨r,hr.1,(by linarith [hr.2])⟩,e⟩

private theorem phaseClock_edge_factors :
    FactorsThrough (edgeMap source target (0:Fin 2)) phaseClock := by
  intro a b e
  have ll (u : unitInterval) (hu : u ≠ 1) : (u:ℝ) ∈ Ico 0 (0+1) :=
    ⟨u.property.1,by
      have h : (u:ℝ) ≠ 1 := fun q => hu (Subtype.ext q)
      linarith [lt_of_le_of_ne u.property.2 h]⟩
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 1
    · rw [hb]
    · have h0 : (0:ℝ) ∈ Ico (0:ℝ) (0+1) := by constructor <;> norm_num
      rw [phaseClock_one,←phaseClock_zero] at e
      have ee : (0:ℝ) = b := phase_inj_period 1 (by norm_num) 0 h0 (ll b hb) e
      have bb : b = 0 := Subtype.ext ee.symm
      rw [bb,edgeMap_one,edgeMap_zero]
  · by_cases hb : b = 1
    · subst b
      have h0 : (0:ℝ) ∈ Ico (0:ℝ) (0+1) := by constructor <;> norm_num
      rw [phaseClock_one,←phaseClock_zero] at e
      have ee : (a:ℝ) = 0 := phase_inj_period 1 (by norm_num) 0 (ll a ha) h0 e
      have aa : a = 0 := Subtype.ext ee
      rw [aa,edgeMap_zero,edgeMap_one]
    · have ee : (a:ℝ)=b := phase_inj_period 1 (by norm_num) 0 (ll a ha) (ll b hb) e
      rw [show a = b from Subtype.ext ee]

private def circleInActualGraph : C(Circle,Graph) :=
  ((phaseClock.continuous.isClosedMap).isQuotientMap phaseClock.continuous phaseClock_surj).lift
    (f:=phaseClock) (edgeMap source target (0:Fin 2)) phaseClock_edge_factors

private def circleProjectionRaw : C(Raw Vertex Edge,Circle) :=
  ⟨Sum.elim (fun _ => 1) (fun p => if p.1=(0:Fin 2) then phaseClock p.2 else 1),by
    apply Continuous.sumElim continuous_const
    apply continuous_prod_of_discrete_left.mpr
    intro j
    by_cases h : j=(0:Fin 2)
    · simpa only [ite_eq_left h] using phaseClock.continuous
    · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : unitInterval => (1:Circle)))⟩

private theorem circleProjectionRaw_factors :
    FactorsThrough circleProjectionRaw (quotientContinuousMap source target) := by
  intro a b h
  have hh := (quotientMap_eq_iff_eqvGen source target a b).mp h
  clear h
  induction hh with
  | rel a b h =>
    cases h with
    | start j =>
      change (if j=(0:Fin 2) then phaseClock 0 else 1) = _
      simp [phaseClock_zero,circleProjectionRaw]
    | finish j =>
      change (if j=(0:Fin 2) then phaseClock 1 else 1) = _
      simp [phaseClock_one,circleProjectionRaw]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact hi.trans hj

private def circleOutActualGraph : C(Graph,Circle) :=
  (isQuotientMap_quotientMap source target).lift (f:=quotientContinuousMap source target)
    circleProjectionRaw circleProjectionRaw_factors

theorem circle_split_into_actual_two_band_graph :
    ∃ (i : C(Circle,Graph)) (p : C(Graph,Circle)), p.comp i = ContinuousMap.id Circle := by
  refine ⟨circleInActualGraph,circleOutActualGraph,?_⟩
  apply ContinuousMap.ext
  intro z
  obtain ⟨u,rfl⟩ := phaseClock_surj z
  have h := DFunLike.congr_fun
    (((phaseClock.continuous.isClosedMap).isQuotientMap phaseClock.continuous phaseClock_surj).lift_comp
      (f:=phaseClock) (edgeMap source target (0:Fin 2)) phaseClock_edge_factors) u
  change circleInActualGraph (phaseClock u) = _ at h
  change circleOutActualGraph (circleInActualGraph (phaseClock u)) = phaseClock u
  rw [h]
  exact (DFunLike.congr_fun ((isQuotientMap_quotientMap source target).lift_comp
    (f:=quotientContinuousMap source target) circleProjectionRaw circleProjectionRaw_factors)
      (Sum.inr ((0:Fin 2),u))).trans (by simp [circleProjectionRaw])

theorem original_circle_above_one (n : ℕ) (hn : 2 ≤ n) : IsZero (H Circle n) := by
  obtain ⟨i,p,e⟩ := circle_split_into_actual_two_band_graph
  let F := ((singularHomologyFunctor (ModuleCat ℚ) n).obj rationalCoefficient)
  have z := actual_two_band_graph_above_one n hn
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← F.map_id,←show TopCat.ofHom i ≫ TopCat.ofHom p = 𝟙 _ from congrArg TopCat.ofHom e,
    F.map_comp,z.eq_of_tgt (F.map (TopCat.ofHom i)) 0,zero_comp]

def originalCircleRationalH1 : H Circle 1 ≃ₗ[ℚ] ℚ := by
  let A : AbelianLoopModule (1:Circle) ≃ₗ[ℤ] ℤ :=
    (circlePi1EquivInt.abelianizationCongr.trans
      (Abelianization.equivOfComm (H:=Multiplicative ℤ)).symm).toAdditiveLeft.toIntLinearEquiv
  let B : (ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] ℚ :=
    LinearEquiv.ofBijective (TensorProduct.rid ℤ ℚ).toAddMonoidHom.toRatLinearMap
      (TensorProduct.rid ℤ ℚ).bijective
  exact (degreeOneHurewiczQ (1:Circle)).symm.trans ((A.baseChange ℤ ℚ).trans B)

#print axioms actualGraphPathConnected
#print axioms actual_two_band_graph_above_one
#print axioms circle_split_into_actual_two_band_graph
#print axioms original_circle_above_one
#print axioms originalCircleRationalH1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerRanks
