import KnotHolonomy.ContractRevision20261020.NativeCurvatureDifferenceBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Continuity of the SAME original curvature polynomial in its genuine
weighted coefficient norms. The measure is passed unchanged, so the statements
apply in particular to restrictions of the original metric measure. The L4/L2
estimates and measurability are explicit intermediate analytic inputs; this
file does not assert that the full completion/regularity obligations are solved. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeCurvatureDifferenceBounds NativeMetricCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

private theorem curvature_square_to_norm_bound (x d a b c : ℝ)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsq : x^2 ≤ 8 * d^2 + 16 * (a^2+b^2) * c^2) :
    x ≤ 3*d + 4*(a+b)*c := by
  have hcross1 : 0 ≤ d * (a+b) * c := mul_nonneg (mul_nonneg hd (add_nonneg ha hb)) hc
  have hcross2 : 0 ≤ a * b * c^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg c)
  have hupper : x^2 ≤ (3*d + 4*(a+b)*c)^2 := by
    nlinarith [sq_nonneg d]
  exact (sq_le_sq₀ hx (by positivity)).mp hupper

section HolderBound
variable {X A B C D H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
  [NormedAddCommGroup D] [NormedAddCommGroup H]
  (μ : Measure X)

private theorem eLpNorm_of_curvature_norm_bound
    (a : X → A) (b : X → B) (c : X → C) (d : X → D) (h : X → H)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) (hd : AEStronglyMeasurable d μ)
    (hh : AEStronglyMeasurable h μ)
    (hbound : ∀ᵐ x ∂μ, ‖h x‖ ≤ 3*‖d x‖ + 4*(‖a x‖+‖b x‖)*‖c x‖) :
    eLpNorm h 2 μ ≤ 3 * eLpNorm d 2 μ +
      4 * (eLpNorm a 4 μ + eLpNorm b 4 μ) * eLpNorm c 4 μ := by
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using h⟩
  have hproduct : eLpNorm (fun x => (‖a x‖+‖b x‖)*‖c x‖) 2 μ ≤
      (eLpNorm a 4 μ + eLpNorm b 4 μ) * eLpNorm c 4 μ := by
    have hholder := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := (4 : ℝ≥0∞)) (q := (4 : ℝ≥0∞)) (r := (2 : ℝ≥0∞))
      (fun x y : ℝ => x*y) (1 : ℝ≥0) (by fun_prop)
      (ha.norm.add hb.norm) hc.norm
      (Eventually.of_forall (fun x => by
        simp only [NNReal.coe_one, one_mul, norm_mul]
        exact le_rfl))
    have hsum : eLpNorm (fun x => ‖a x‖+‖b x‖) 4 μ ≤
        eLpNorm a 4 μ + eLpNorm b 4 μ := by
      convert!
        (eLpNorm_add_le (f := fun x => ‖a x‖) (g := fun x => ‖b x‖)
          (p := (4 : ℝ≥0∞)) (μ := μ) (by norm_num)) using 1 <;>
        simp only [eLpNorm_norm a ha, eLpNorm_norm b hb, Pi.add_apply]
    have hholder' : eLpNorm (fun x => (‖a x‖+‖b x‖)*‖c x‖) 2 μ ≤
        eLpNorm (fun x => ‖a x‖+‖b x‖) 4 μ * eLpNorm c 4 μ := by
      convert! hholder using 1 <;>
        simp only [ENNReal.coe_one, one_mul, eLpNorm_norm c hc, Pi.add_apply] <;> rfl
    exact hholder'.trans (mul_le_mul' hsum le_rfl)
  calc
    eLpNorm h 2 μ ≤ eLpNorm
        ((3 : ℝ) • (fun x => ‖d x‖) +
          (4 : ℝ) • (fun x => (‖a x‖+‖b x‖)*‖c x‖)) 2 μ := by
      apply eLpNorm_mono_ae_real hh
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hbound
    _ ≤ eLpNorm ((3 : ℝ) • (fun x => ‖d x‖)) 2 μ +
        eLpNorm ((4 : ℝ) • (fun x => (‖a x‖+‖b x‖)*‖c x‖)) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ = 3 * eLpNorm d 2 μ +
        4 * eLpNorm (fun x => (‖a x‖+‖b x‖)*‖c x‖) 2 μ := by
      rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm d hd]
      norm_num [enorm_eq_nnnorm]
    _ ≤ 3 * eLpNorm d 2 μ +
        4 * ((eLpNorm a 4 μ + eLpNorm b 4 μ) * eLpNorm c 4 μ) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hproduct)
    _ = _ := by rw [mul_assoc]

end HolderBound

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)

local instance nativeCurvatureLpMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- Exact linearity of the already fixed original coefficient function. -/
theorem originalCoefficient_sub {p : ℕ} (a b : ASDAdjoint.CovariantTensor E p) :
    ASDDomains.nativeTensorCoefficient E J g (a-b) =
      ASDDomains.nativeTensorCoefficient E J g a - ASDDomains.nativeTensorCoefficient E J g b := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualWeightedTensor_sub AdjointModel
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis g (fun _ => 1) a b

/-- Notation only: the literal original metric coefficient array of F. -/
abbrev curvatureCoefficients (F : ASDClosedGraph.TwoForm E) :=
  ASDDomains.nativeTensorCoefficient E J g (fun q => (F q).toContinuousMultilinearMap)

theorem curvatureCoefficients_sub (F H : ASDClosedGraph.TwoForm E) :
    curvatureCoefficients E J g (F-H) =
      curvatureCoefficients E J g F - curvatureCoefficients E J g H := by
  exact originalCoefficient_sub E J g
    (fun q => (F q).toContinuousMultilinearMap) (fun q => (H q).toContinuousMultilinearMap)

/-- Rational-constant norm form of the previously verified exact squared
curvature estimate. All coefficient arrays retain the original fiber metric. -/
theorem actualWeakCurvature_difference_coefficient_norm_bound
    (a b : ASDAdjoint.CovariantTensor E 1) (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    ‖(curvatureCoefficients E J g (actualWeakCurvature E a da Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) q‖ ≤
      3 * ‖(ASDDomains.nativeTensorCoefficient E J g da -
        ASDDomains.nativeTensorCoefficient E J g db) q‖ +
      4 * (‖ASDDomains.nativeTensorCoefficient E J g a q‖ +
        ‖ASDDomains.nativeTensorCoefficient E J g b q‖) *
      ‖(ASDDomains.nativeTensorCoefficient E J g a -
        ASDDomains.nativeTensorCoefficient E J g b) q‖ := by
  have hsq := actualWeakCurvature_difference_nativeCoefficient_sq_bound E J g a b da db Fref q
  change ‖curvatureCoefficients E J g
      (actualWeakCurvature E a da Fref - actualWeakCurvature E b db Fref) q‖^2 ≤ _ at hsq
  rw [curvatureCoefficients_sub] at hsq
  simp only [originalCoefficient_sub] at hsq
  exact curvature_square_to_norm_bound _ _ _ _ _
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hsq

variable (μ : ASDGeometry.VolumeMeasure G)

/-- The exact same-Fref curvature difference obeys the genuine L4×L4→L2
Hölder estimate in the given ORIGINAL measure (including any restriction). -/
theorem actualWeakCurvature_difference_eLpNorm_bound
    (a b : ASDAdjoint.CovariantTensor E 1) (da db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g a) μ)
    (hb : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g b) μ)
    (hda : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g da) μ)
    (hdb : AEStronglyMeasurable (ASDDomains.nativeTensorCoefficient E J g db) μ)
    (hF : AEStronglyMeasurable
      (curvatureCoefficients E J g (actualWeakCurvature E a da Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) μ) :
    eLpNorm (curvatureCoefficients E J g (actualWeakCurvature E a da Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) 2 μ ≤
      3 * eLpNorm (ASDDomains.nativeTensorCoefficient E J g da -
        ASDDomains.nativeTensorCoefficient E J g db) 2 μ +
      4 * (eLpNorm (ASDDomains.nativeTensorCoefficient E J g a) 4 μ +
        eLpNorm (ASDDomains.nativeTensorCoefficient E J g b) 4 μ) *
      eLpNorm (ASDDomains.nativeTensorCoefficient E J g a -
        ASDDomains.nativeTensorCoefficient E J g b) 4 μ := by
  exact eLpNorm_of_curvature_norm_bound μ _ _ _ _ _
    ha hb (ha.sub hb) (hda.sub hdb) hF
    (Eventually.of_forall (actualWeakCurvature_difference_coefficient_norm_bound
      E J g a b da db Fref))

/-- Genuine L4 convergence of the original one-form coefficients and genuine
L2 convergence of the original first-jet coefficients imply L2 convergence
of their SAME native curvature polynomial, with one fixed genuine Fref.
No reference curvature is reselected along the sequence. -/
theorem actualWeakCurvature_eLpNorm_tendsto {ι : Type*} {l : Filter ι}
    (a : ι → ASDAdjoint.CovariantTensor E 1) (b : ASDAdjoint.CovariantTensor E 1)
    (da : ι → ASDAdjoint.CovariantTensor E 2) (db : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E)
    (ha : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (a N)) 4 μ)
    (hb : MemLp (ASDDomains.nativeTensorCoefficient E J g b) 4 μ)
    (hda : ∀ N, MemLp (ASDDomains.nativeTensorCoefficient E J g (da N)) 2 μ)
    (hdb : MemLp (ASDDomains.nativeTensorCoefficient E J g db) 2 μ)
    (hF : ∀ N, AEStronglyMeasurable
      (curvatureCoefficients E J g (actualWeakCurvature E (a N) (da N) Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) μ)
    (hconvA : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (a N) -
        ASDDomains.nativeTensorCoefficient E J g b) 4 μ) l (𝓝 0))
    (hconvD : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (da N) -
        ASDDomains.nativeTensorCoefficient E J g db) 2 μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (curvatureCoefficients E J g (actualWeakCurvature E (a N) (da N) Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) 2 μ) l (𝓝 0) := by
  let β := eLpNorm (ASDDomains.nativeTensorCoefficient E J g b) 4 μ
  let errA := fun N => eLpNorm (ASDDomains.nativeTensorCoefficient E J g (a N) -
    ASDDomains.nativeTensorCoefficient E J g b) 4 μ
  let errD := fun N => eLpNorm (ASDDomains.nativeTensorCoefficient E J g (da N) -
    ASDDomains.nativeTensorCoefficient E J g db) 2 μ
  have hβ : β < ⊤ := hb
  have hbound (N : ι) : eLpNorm
      (curvatureCoefficients E J g (actualWeakCurvature E (a N) (da N) Fref) -
        curvatureCoefficients E J g (actualWeakCurvature E b db Fref)) 2 μ ≤
      3 * errD N + 4 * (errA N + β + β) * errA N := by
    have htriangle : eLpNorm (ASDDomains.nativeTensorCoefficient E J g (a N)) 4 μ ≤
        errA N + β := by
      simpa only [sub_add_cancel] using
        (eLpNorm_add_le (p := (4 : ℝ≥0∞)) (μ := μ)
          (f := ASDDomains.nativeTensorCoefficient E J g (a N) -
            ASDDomains.nativeTensorCoefficient E J g b)
          (g := ASDDomains.nativeTensorCoefficient E J g b) (by norm_num))
    have h := actualWeakCurvature_difference_eLpNorm_bound E J g μ (a N) b (da N) db Fref
      (ha N).aestronglyMeasurable hb.aestronglyMeasurable
      (hda N).aestronglyMeasurable hdb.aestronglyMeasurable (hF N)
    apply h.trans
    exact add_le_add le_rfl
      (mul_le_mul' (mul_le_mul' le_rfl (add_le_add htriangle le_rfl)) le_rfl)
  have hsum : Tendsto (fun N => errA N + β + β) l (𝓝 (β+β)) := by
    simpa only [zero_add] using (hconvA.add tendsto_const_nhds).add tendsto_const_nhds
  have hfactor : Tendsto (fun N => (4 : ℝ≥0∞) * (errA N + β + β)) l
      (𝓝 ((4 : ℝ≥0∞) * (β+β))) :=
    ENNReal.Tendsto.const_mul hsum (Or.inr (by norm_num))
  have hfinite : (4 : ℝ≥0∞) * (β+β) < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hβ,hβ⟩)
  have hproduct : Tendsto (fun N => (4 : ℝ≥0∞) * (errA N + β + β) * errA N)
      l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.mul hfactor (Or.inr ENNReal.zero_ne_top) hconvA (Or.inr hfinite.ne)
  have hlinear : Tendsto (fun N => (3 : ℝ≥0∞) * errD N) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconvD (Or.inr (by norm_num))
  have hupper : Tendsto (fun N => 3 * errD N + 4 * (errA N + β + β) * errA N)
      l (𝓝 0) := by
    simpa only [zero_add] using hlinear.add hproduct
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) hbound

#print axioms actualWeakCurvature_difference_eLpNorm_bound
#print axioms actualWeakCurvature_eLpNorm_tendsto

end KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence
