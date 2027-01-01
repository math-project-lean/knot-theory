import KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity
import KnotHolonomy.ContractRevision20261020.NativeScalarChartDifferential

/-! The intrinsic derivative-test pairing for the genuine physical
three-form. This is the original scalar differential wedged with that
same three-form, divided by the original signed metric volume. Its chart
formula therefore glues without any preferred-frame regularity assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def scalarThreeWedge (L : V →L[ℝ] ℝ) (C : V [⋀^Fin 3]→L[ℝ] ℝ) :
    V [⋀^Fin 4]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight C)

theorem scalarThreeWedge_apply (L : V →L[ℝ] ℝ) (C : V [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin 4 → V) :
    scalarThreeWedge L C v =
      L (v 0) * C ![v 1,v 2,v 3] - L (v 1) * C ![v 0,v 2,v 3] +
      L (v 2) * C ![v 0,v 1,v 3] - L (v 3) * C ![v 0,v 1,v 2] := by
  have h0 : Fin.removeNth (0 : Fin 4) v = ![v 1,v 2,v 3] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 4) v = ![v 0,v 2,v 3] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 4) v = ![v 0,v 1,v 3] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.removeNth (3 : Fin 4) v = ![v 0,v 1,v 2] := by
    ext i; fin_cases i <;> rfl
  rw [scalarThreeWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, neg_smul, smul_eq_mul]
  norm_num
  change Fin.tail v = ![v 1,v 2,v 3] at h0
  rw [h0,h1,h2,h3]
  ring

theorem scalarThreeWedge_pullback
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : W →L[ℝ] V) (L : V →L[ℝ] ℝ) (C : V [⋀^Fin 3]→L[ℝ] ℝ)
    (v : Fin 4 → W) :
    scalarThreeWedge (L.comp D) (C.compContinuousLinearMap D) v =
      scalarThreeWedge L C (fun i => D (v i)) := by
  have hmap (a b c : W) : (fun i : Fin 3 => D (![a,b,c] i)) = ![D a,D b,D c] := by
    funext i; fin_cases i <;> rfl
  simp only [scalarThreeWedge_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hmap]

theorem scalarThreeWedge_add_left (L M : V →L[ℝ] ℝ)
    (C : V [⋀^Fin 3]→L[ℝ] ℝ) :
    scalarThreeWedge (L+M) C = scalarThreeWedge L C + scalarThreeWedge M C := by
  ext v
  simp only [scalarThreeWedge_apply, ContinuousLinearMap.add_apply,
    ContinuousAlternatingMap.add_apply]
  ring

theorem scalarThreeWedge_smul_left (r : ℝ) (L : V →L[ℝ] ℝ)
    (C : V [⋀^Fin 3]→L[ℝ] ℝ) :
    scalarThreeWedge (r • L) C = r • scalarThreeWedge L C := by
  ext v
  simp only [scalarThreeWedge_apply, ContinuousLinearMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring
end Algebra

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : Metric G)
local instance (q : Complement G) : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
  inferInstanceAs (NormedAddCommGroup (Model 4))
local instance (q : Complement G) : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
  inferInstanceAs (NormedSpace ℝ (Model 4))

def physicalScalarThreePairing
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f : Complement G → ℝ) (q : Complement G) : ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact scalarThreeWedge (mvfderiv (𝓡 4) f q) (C q) (tangentFrame G q) /
    volumeCoefficient G g q

theorem physicalScalarThreePairing_any_basis
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f : Complement G → ℝ) (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    physicalScalarThreePairing G g C f q =
      scalarThreeWedge (mvfderiv (𝓡 4) f q) (C q) b /
        (nativeScalarOrientationSign (orientationForm G q b) *
          Real.sqrt ((actualMetricBilinear g q).toMatrix b).det) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeFourFormRatio_any_basis G g q _ b

theorem physicalScalarThreePairing_chart_weighted
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f : Complement G → ℝ) (a : Complement G) (z : Model 4)
    (hz : letI := G.ambientCharts; z ∈ (extChartAt (𝓡 4) a).target) :
    letI := G.ambientCharts; letI := G.ambientManifold
    Real.sqrt (chartMetricGram G g a z).det *
        physicalScalarThreePairing G g C f ((extChartAt (𝓡 4) a).symm z) =
      nativeScalarOrientationSign (nativeComplementOrientationCoefficient G a z) *
        scalarThreeWedge (mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z))
          (C ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := physicalScalarThreePairing_any_basis G g C f
    ((extChartAt (𝓡 4) a).symm z) (actualChartTangentBasis a z hz)
  have hg : (actualMetricBilinear g ((extChartAt (𝓡 4) a).symm z)).toMatrix
      (actualChartTangentBasis a z hz) = chartMetricGram G g a z := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualChartTangentBasis_apply]
    rfl
  have hb : (actualChartTangentBasis a z hz : Fin 4 →
      TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) = chartFrame a z :=
    funext (actualChartTangentBasis_apply a z hz)
  rw [hg,hb] at h
  rw [h]
  have hr : Real.sqrt (chartMetricGram G g a z).det ≠ 0 :=
    (actualChartDensity_pos g a z hz).ne'
  change _ = nativeScalarOrientationSign
    (orientationForm G ((extChartAt (𝓡 4) a).symm z) (chartFrame a z)) * _
  unfold nativeScalarOrientationSign
  split <;> field_simp [hr] <;> ring

theorem physicalScalarThreePairing_zero
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (q : Complement G) : physicalScalarThreePairing G g C (fun _ => 0) q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  simp only [physicalScalarThreePairing, mvfderiv_const, scalarThreeWedge_apply,
    ContinuousLinearMap.zero_apply, zero_mul, sub_self, add_zero, sub_zero, zero_div]

theorem physicalScalarThreePairing_add
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f h : Complement G → ℝ) (q : Complement G)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f q)
    (hh : letI := G.ambientCharts; letI := G.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) h q) :
    physicalScalarThreePairing G g C (fun x => f x+h x) q =
      physicalScalarThreePairing G g C f q + physicalScalarThreePairing G g C h q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  unfold physicalScalarThreePairing
  rw [mvfderiv_fun_add hf hh, scalarThreeWedge_add_left,
    ContinuousAlternatingMap.add_apply, add_div]

theorem physicalScalarThreePairing_finset_sum
    {ι : Type*} (T : Finset ι)
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f : ι → Complement G → ℝ) (q : Complement G)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      ∀ i ∈ T, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (f i) q) :
    physicalScalarThreePairing G g C (fun x => ∑ i ∈ T, f i x) q =
      ∑ i ∈ T, physicalScalarThreePairing G g C (f i) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, physicalScalarThreePairing_zero]
  | @insert i T hi ih =>
    have hsumdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun x => ∑ j ∈ T, f j x) q := by
      have he : (fun x => ∑ j ∈ T, f j x) = ∑ j ∈ T, f j := by
        funext x; simp only [Finset.sum_apply]
      rw [he]
      exact MDifferentiableAt.sum (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [physicalScalarThreePairing_add G g C _ _ q (hf i (Finset.mem_insert_self i T))
      hsumdiff,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

#print axioms scalarThreeWedge_apply
#print axioms scalarThreeWedge_pullback
#print axioms physicalScalarThreePairing_chart_weighted
#print axioms physicalScalarThreePairing_finset_sum
end KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing
end
