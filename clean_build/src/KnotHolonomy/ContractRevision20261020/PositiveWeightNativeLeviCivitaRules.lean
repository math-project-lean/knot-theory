import KnotHolonomy.ContractRevision20261020.NativeLeviCivitaDirectionAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeMetricDerivative

/-!
The differentiated argument of the literal original Levi-Civita expression
satisfies additivity and the scalar Leibniz rule for genuinely differentiable
actual sections. No replacement connection or extra smoothness hypothesis is
introduced. The scalar derivative is the original manifold derivative.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Genuine differentiability of an actual tangent section gives
Fréchet differentiability of its original coordinate vector. -/
theorem nativeChartVector_differentiableAt (a : M)
    (Y : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) :
    DifferentiableAt ℝ (chartVector a Y) z := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hx : (extChartAt (𝓡 n) a).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  have hc := (e.mdifferentiableAt_section_iff (𝓡 n) Y hx).mp hY
  have hinv :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  apply (hc.comp z hinv).differentiableAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  exact chartVector_eq_native_coordinates a Y w hw

theorem nativeChartVector_differentiableAt_center (q : M)
    (Y : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    DifferentiableAt ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q) := by
  apply nativeChartVector_differentiableAt q Y _ (mem_extChartAt_target q)
  have hbase : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    extChartAt_to_inv (I := 𝓡 n) q
  rw [hbase]
  exact hY

theorem nativeScalar_chart_pullback_differentiableAt (a q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (phi : M → ℝ)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q) :
    DifferentiableAt ℝ (phi ∘ (extChartAt (𝓡 n) a).symm)
      ((extChartAt (𝓡 n) a) q) := by
  have hz := (extChartAt (𝓡 n) a).map_source hq
  have hiq : (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q) = q :=
    (extChartAt (𝓡 n) a).left_inv hq
  have hphi' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi
      ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q)) := by
    rw [hiq]
    exact hphi
  have hinv :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  exact (hphi'.comp _ hinv).differentiableAt

/-- Additivity in the differentiated actual tangent field. The direction
field is arbitrary and the differentiated fields only need differentiability. -/
theorem nativeLeviCivita_section_add (g : SmoothMetric (n := n) M)
    (Y Z X : VectorField (n := n) (M := M)) (q : M)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    leviCivitaFormula g (Y + Z) X q =
      leviCivitaFormula g Y X q + leviCivitaFormula g Z X q := by
  have hYc := nativeChartVector_differentiableAt_center q Y hY
  have hZc := nativeChartVector_differentiableAt_center q Z hZ
  have hadd : chartVector q (Y + Z) = fun z => chartVector q Y z + chartVector q Z z :=
    funext (fun z => nativeChartVector_add q Y Z z)
  apply (tangentCoordinates q).injective
  rw [map_add]
  apply PiLp.ext
  intro out
  simp only [PiLp.add_apply, nativeLeviCivita_coordinate_component]
  rw [hadd, fderiv_fun_add hYc hZc]
  simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

/-- The original varying-chart Levi-Civita formula has the genuine scalar
Leibniz rule. The derivative term is that of the same actual scalar field,
at the same basepoint and on the same actual direction vector. -/
theorem nativeLeviCivita_section_leibniz (g : SmoothMetric (n := n) M)
    (Y X : VectorField (n := n) (M := M)) (phi : M → ℝ) (q : M)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hphi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) phi q) :
    leviCivitaFormula g (phi • Y) X q =
      phi q • leviCivitaFormula g Y X q + mvfderiv (𝓡 n) phi q (X q) • Y q := by
  let z := (extChartAt (𝓡 n) q) q
  let f : Model n → ℝ := phi ∘ (extChartAt (𝓡 n) q).symm
  have hYc : DifferentiableAt ℝ (chartVector q Y) z :=
    nativeChartVector_differentiableAt_center q Y hY
  have hf : DifferentiableAt ℝ f z :=
    nativeScalar_chart_pullback_differentiableAt q q (mem_extChartAt_source q) phi hphi
  have hfz : f z = phi q := by
    dsimp only [f, z, Function.comp_def]
    rw [extChartAt_to_inv]
  have hcv : chartVector q (phi • Y) = fun w => f w • chartVector q Y w :=
    funext (fun w => nativeChartVector_smul q phi Y w)
  have hcvz : chartVector q (phi • Y) z = phi q • chartVector q Y z := by
    rw [hcv]
    change f z • chartVector q Y z = phi q • chartVector q Y z
    rw [hfz]
  have hdf : fderiv ℝ f z (chartVector q X z) = mvfderiv (𝓡 n) phi q (X q) :=
    (nativeScalar_mvfderiv_of_chart_germ q q (mem_extChartAt_source q)
      phi f X hf (nativeScalar_chart_germ q q (mem_extChartAt_source q) phi)).symm
  have hd : fderiv ℝ (chartVector q (phi • Y)) z (chartVector q X z) =
      phi q • fderiv ℝ (chartVector q Y) z (chartVector q X z) +
        mvfderiv (𝓡 n) phi q (X q) • chartVector q Y z := by
    rw [hcv, fderiv_fun_smul hf hYc]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hfz, hdf]
  have hGamma (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
        chartVector q X z i * chartVector q (phi • Y) z j) =
      phi q * (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
        chartVector q X z i * chartVector q Y z j) := by
    rw [hcvz]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hcoefficient (out : Fin n) :
      (fderiv ℝ (chartVector q (phi • Y)) z (chartVector q X z)) out +
        (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
          chartVector q X z i * chartVector q (phi • Y) z j) =
      phi q * ((fderiv ℝ (chartVector q Y) z (chartVector q X z)) out +
        ∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j *
          chartVector q X z i * chartVector q Y z j) +
      mvfderiv (𝓡 n) phi q (X q) * chartVector q Y z out := by
    rw [hd, hGamma]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  apply (tangentCoordinates q).injective
  rw [map_add, map_smul, map_smul]
  apply PiLp.ext
  intro out
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    nativeLeviCivita_coordinate_component]
  rw [← chartVector_at_center q Y]
  exact hcoefficient out

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
