import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFixedChartLeviCivita
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaRules

/-!
SOURCE_ONLY.  This is the one fixed-chart LC direction needed by the
genuine translated ordinary tensor.  A locally smooth actual field is
expanded in the original fixed frame.  The existing original LC sum,
Leibniz, germ and fixed-frame formula supply its coordinate derivative.
No global model metric, new connection, or invariant-atlas premise is
introduced.  Only the case where both field values are actual coordinate
basis values is exported, for use in the finite tensor contraction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryFixedFrameLeviCivita
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

private theorem direction_of_value (g : SmoothMetric (n := 4) M)
    (Y X Z : VectorField (n := 4) (M := M)) (x : M) (he : X x = Z x) :
    leviCivitaFormula g Y X x = leviCivitaFormula g Y Z x := by
  have hc : chartVector x X ((extChartAt (𝓡 4) x) x) =
      chartVector x Z ((extChartAt (𝓡 4) x) x) := by
    rw [chartVector_at_center,chartVector_at_center,he]
  simp only [leviCivitaFormula,hc]

private theorem section_sum (g : SmoothMetric (n := 4) M)
    {I : Type*} (F : I → VectorField (n := 4) (M := M))
    (X : VectorField (n := 4) (M := M)) (x : M) (s : Finset I)
    (hF : ∀ i ∈ s, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,F i y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) x) :
    leviCivitaFormula g (∑ i ∈ s, F i) X x =
      ∑ i ∈ s, leviCivitaFormula g (F i) X x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hzero : chartVector x (0 : VectorField (n := 4) (M := M)) =
          fun _ => 0 := by
        funext z
        simp only [chartVector,Pi.zero_apply,map_zero]
      simp [leviCivitaFormula,hzero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      rw [nativeLeviCivita_section_add g (F i) (∑ j ∈ s,F j) X x
        ((hF i (Finset.mem_insert_self _ _)).mdifferentiableAt (by simp))
        (by simpa only [Finset.sum_apply] using
          ((ContMDiffAt.sum_section fun j hj =>
            hF j (Finset.mem_insert_of_mem hj)).mdifferentiableAt (by simp)))]
      rw [ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

/-- Original LC on actual smooth fields whose values are the fixed chart
basis.  The derivative is of the SAME original chartVector; every
Christoffel correction is retained with the original order of slots. -/
theorem actualFixedChart_basisValues_leviCivita
    (g : SmoothMetric (n := 4) M) (a : M) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (X Y : VectorField (n := 4) (M := M))
    (hY : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun x => (⟨x,Y x⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
      ((extChartAt (𝓡 4) a).symm z))
    (i j : Fin 4)
    (hXvalue : X ((extChartAt (𝓡 4) a).symm z) = chartFrame a z i)
    (hYvalue : chartVector a Y z = EuclideanSpace.basisFun (Fin 4) ℝ j) :
    leviCivitaFormula g Y X ((extChartAt (𝓡 4) a).symm z) =
      ∑ l : Fin 4, ((fderiv ℝ (chartVector a Y) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) l+christoffel g a z l i j) •
          chartFrame a z l := by
  classical
  let e := extChartAt (𝓡 4) a
  let x := e.symm z
  let E : Fin 4 → VectorField (n := 4) (M := M) := nativeFixedChartField a
  let phi : Fin 4 → M → ℝ := fun l y => chartVector a Y (e y) l
  have hx : x ∈ e.source := e.map_target hz
  have hex : e x = z := e.right_inv hz
  have hxbase : x ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx
  have hE (l : Fin 4) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,E l y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) x :=
    nativeFixedChartField_contMDiffAt a l x hxbase
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e x :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hx)
  have hphi (l : Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (phi l) x := by
    have hlocal := chartVector_component_contDiffAt a Y z hz hY l
    have hlocal' : ContDiffAt ℝ ∞ (fun w => chartVector a Y w l) (e x) := by
      rw [hex]
      exact hlocal
    exact hlocal'.contMDiffAt.comp x he
  have hsum : ∀ᶠ y in 𝓝 x, Y y = (∑ l : Fin 4, phi l • E l) y := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hx] with y hy
    have hv := vector_eq_chartFrame_sum a Y (e y) (e.map_source hy)
    rw [e.left_inv hy] at hv
    calc
      Y y = ∑ l : Fin 4, chartVector a Y (e y) l • chartFrame a (e y) l := hv
      _ = (∑ l : Fin 4, phi l • E l) y := by
        simp only [Finset.sum_apply,Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro l _
        congr 1
        have hEvalue := nativeFixedChartField_on_chart a (e y) (e.map_source hy) l
        rw [e.left_inv hy] at hEvalue
        exact hEvalue.symm
  have hdir : leviCivitaFormula g Y X x = leviCivitaFormula g Y (E i) x :=
    direction_of_value g Y X (E i) x
      (hXvalue.trans (nativeFixedChartField_on_chart a z hz i).symm)
  have hsumLC := nativeLeviCivita_germ_congr g Y (∑ l : Fin 4,phi l • E l)
    (E i) (E i) x hsum (Eventually.of_forall fun _ => rfl)
  have hsumSmooth (l : Fin 4) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,(phi l • E l) y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) x :=
    (hphi l).smul_section (hE l)
  have hdiff (l : Fin 4) : mvfderiv (𝓡 4) (phi l) x (E i x) =
      (fderiv ℝ (chartVector a Y) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) l := by
    have hchain := nativeScalarChartDerivative a z hz (phi l)
      ((hphi l).mdifferentiableAt (by simp)) i
    have hg : (fun w => phi l (e.symm w)) =ᶠ[𝓝 z]
        (fun w => chartVector a Y w l) := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with w hw
      change chartVector a Y (e (e.symm w)) l = _
      rw [e.right_inv hw]
    rw [hg.fderiv_eq] at hchain
    dsimp only [E,x,e]
    rw [nativeFixedChartField_on_chart a z hz i]
    exact hchain.symm.trans (chartVector_component_fderiv a Y z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) hz hY l)
  have hvalue (l : Fin 4) : phi l x = (EuclideanSpace.basisFun (Fin 4) ℝ j) l := by
    dsimp only [phi]
    rw [hex,hYvalue]
  have hexpand : leviCivitaFormula g Y X x =
      ∑ l : Fin 4, ((EuclideanSpace.basisFun (Fin 4) ℝ j) l •
          (∑ o : Fin 4, christoffel g a z o i l • chartFrame a z o) +
        (fderiv ℝ (chartVector a Y) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) l •
          chartFrame a z l) := by
    rw [hdir,hsumLC,section_sum g (fun l => phi l • E l) (E i) x Finset.univ
      (fun l _ => hsumSmooth l)]
    apply Finset.sum_congr rfl
    intro l _
    rw [nativeLeviCivita_section_leibniz g (E l) (E i) (phi l) x
      ((hE l).mdifferentiableAt (by simp)) ((hphi l).mdifferentiableAt (by simp)),
      hvalue l,hdiff l]
    dsimp only [E,x,e]
    rw [nativeFixedChartField_on_chart a z hz l,
      nativeLeviCivita_fixedChartFields g a z hz i l]
  rw [hexpand,Finset.sum_add_distrib]
  have hselect : (∑ l : Fin 4, (EuclideanSpace.basisFun (Fin 4) ℝ j) l •
      (∑ o : Fin 4, christoffel g a z o i l • chartFrame a z o)) =
      ∑ o : Fin 4, christoffel g a z o i j • chartFrame a z o := by
    simp [EuclideanSpace.basisFun_apply,PiLp.single_apply,Pi.single_apply]
  rw [hselect]
  simp only [add_smul,Finset.sum_add_distrib]
  abel

#print axioms actualFixedChart_basisValues_leviCivita
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryFixedFrameLeviCivita
end
