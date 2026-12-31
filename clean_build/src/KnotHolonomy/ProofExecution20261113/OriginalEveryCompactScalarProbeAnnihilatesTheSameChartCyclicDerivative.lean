import KnotHolonomy.ProofExecution20261113.OriginalScalarChartPullbackHasItsActualCyclicJet
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative

open OriginalScalarChartPullbackHasItsActualCyclicJet

/- The order of the surviving entries matters. In the odd slots we keep
   the first survivor and transpose the two remaining entries. -/
private def orientedTriple (f : Fin 4 → Model 4) (i : Fin 4) : Fin 3 → Model 4 :=
  let a : Fin 4 → Fin 4 := ![1,0,0,0]
  let d : Fin 4 → Fin 4 := ![2,3,1,2]
  let c : Fin 4 → Fin 4 := ![3,2,3,1]
  ![f (a i),f (d i),f (c i)]

private theorem swap_last_two
    (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (u v w : Model 4) :
    B ![u,w,v] = -B ![u,v,w] := by
  have hswap := B.toAlternatingMap.map_swap ![u,v,w] (i := 1) (j := 2) (by decide)
  have htuple : (![u,v,w] : Fin 3 → Model 4) ∘ Equiv.swap 1 2 = ![u,w,v] := by
    funext k
    fin_cases k <;> rfl
  rw [htuple] at hswap
  exact hswap

private theorem oriented_triple_read
    (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) :
    B (orientedTriple f i) = ((-1 : ℤ) ^ i.val) • B (i.removeNth f) := by
  fin_cases i
  · have h : (0 : Fin 4).removeNth f = ![f 1,f 2,f 3] := by
      funext k
      fin_cases k <;> rfl
    change B ![f 1,f 2,f 3] = ((-1 : ℤ) ^ 0) • B ((0 : Fin 4).removeNth f)
    rw [h, pow_zero, one_smul]
  · have h : (1 : Fin 4).removeNth f = ![f 0,f 2,f 3] := by
      funext k
      fin_cases k <;> rfl
    change B ![f 0,f 3,f 2] = ((-1 : ℤ) ^ 1) • B ((1 : Fin 4).removeNth f)
    rw [h, pow_one, neg_one_smul]
    exact swap_last_two B _ _ _
  · have h : (2 : Fin 4).removeNth f = ![f 0,f 1,f 3] := by
      funext k
      fin_cases k <;> rfl
    change B ![f 0,f 1,f 3] = ((-1 : ℤ) ^ 2) • B ((2 : Fin 4).removeNth f)
    rw [h, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul]
  · have h : (3 : Fin 4).removeNth f = ![f 0,f 1,f 2] := by
      funext k
      fin_cases k <;> rfl
    change B ![f 0,f 2,f 1] = ((-1 : ℤ) ^ 3) • B ((3 : Fin 4).removeNth f)
    rw [h, show (-1 : ℤ) ^ 3 = -1 by norm_num, neg_one_smul]
    exact swap_last_two B _ _ _

/- Evaluate the derivative of the three-form on a fixed triple.
   The four derivatives below are precisely the four terms of dB. -/
private theorem directional_sum_is_exterior
    {B : Model 4 → Model 4 [⋀^Fin 3]→L[ℝ] ℝ} {z : Model 4}
    (hB : DifferentiableAt ℝ B z) (f : Fin 4 → Model 4) :
    (∑ i : Fin 4, fderiv ℝ (fun y => B y (orientedTriple f i)) z (f i)) =
      extDeriv B z f := by
  change _ = ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ B z) f
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_continuousAlternatingMap_apply_const_apply hB]
  exact oriented_triple_read (fderiv ℝ B z (f i)) f i

private theorem exterior_smooth_at
    {A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ} {z : Model 4}
    (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (extDeriv A) z := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ A) z := hA.fderiv_right (by simp)
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ (Model 4) ℝ
  exact alt.contDiff.comp_contDiffAt z hD

private theorem exterior_coefficient_smooth_at
    {A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ} {z : Model 4}
    (hA : ContDiffAt ℝ ∞ A z) (t : Fin 3 → Model 4) :
    ContDiffAt ℝ ∞ (fun y => extDeriv A y t) z := by
  let ev := ContinuousAlternatingMap.apply ℝ (Model 4) ℝ t
  exact ev.contDiff.comp_contDiffAt z (exterior_smooth_at hA)

/- This assertion is local at z. The pullback need not have any
   regularity at the boundary of the chart target. -/
private theorem directional_sum_vanishes_at
    {A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ} {z : Model 4}
    (hA : ContDiffAt ℝ ∞ A z) (f : Fin 4 → Model 4) :
    (∑ i : Fin 4,
      fderiv ℝ (fun y => extDeriv A y (orientedTriple f i)) z (f i)) = 0 := by
  have hB : DifferentiableAt ℝ (extDeriv A) z :=
    (exterior_smooth_at hA).differentiableAt (by simp)
  rw [directional_sum_is_exterior hB f]
  exact congrArg (fun t : Model 4 [⋀^Fin 4]→L[ℝ] ℝ => t f)
    (extDeriv_extDeriv_apply hA (by simp))

/- For integrability of a product, the second factor only has to
   be continuous at points in the topological support of the first. -/
private theorem compact_product_integrable
    {u v : Model 4 → ℝ} (hu : Continuous u) (huK : HasCompactSupport u)
    (hv : ∀ z ∈ tsupport u, ContinuousAt v z) :
    Integrable (fun z => u z * v z) volume := by
  have hcont : Continuous (fun z => u z * v z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport u
    · exact hu.continuousAt.mul (hv z hz)
    · have hzero : (fun y => u y * v y) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        change u y = 0 at hy
        exact (congrArg (· * v y) hy).trans (zero_mul _)
      exact continuousAt_const.congr_of_eventuallyEq hzero
  exact hcont.integrable_of_hasCompactSupport huK.mul_right

/- All three integrability hypotheses in the directional integration by
   parts formula follow from the same probe. The coefficient is only
   differentiated on the support of that probe. -/
private theorem probe_ibp_on_support
    {ψ g : Model 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (hg : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ g z) (v : Model 4) :
    Integrable (fun z => fderiv ℝ ψ z v * g z) volume ∧
    Integrable (fun z => ψ z * fderiv ℝ g z v) volume ∧
    (∫ z, ψ z * fderiv ℝ g z v) = -(∫ z, fderiv ℝ ψ z v * g z) := by
  have hDψ : Continuous (fun z => fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDg (z : Model 4) (hz : z ∈ tsupport ψ) :
      ContinuousAt (fun y => fderiv ℝ g y v) z := by
    have hc : ContDiffAt ℝ ∞ (fderiv ℝ g) z := (hg z hz).fderiv_right (by simp)
    exact hc.continuousAt.clm_apply continuousAt_const
  have hfirst : Integrable (fun z => fderiv ℝ ψ z v * g z) volume := by
    apply compact_product_integrable hDψ (hK.fderiv_apply ℝ v)
    intro z hz
    exact (hg z (tsupport_fderiv_apply_subset ℝ v hz)).continuousAt
  have hsecond : Integrable (fun z => ψ z * fderiv ℝ g z v) volume :=
    compact_product_integrable hψ.continuous hK hDg
  have hprod : Integrable (fun z => ψ z * g z) volume :=
    compact_product_integrable hψ.continuous hK fun z hz => (hg z hz).continuousAt
  exact ⟨hfirst, hsecond, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hfirst hsecond hprod (fun z _ => hψ.differentiable (by simp) z)
    (fun z hz => (hg z hz).differentiableAt (by simp))⟩

/- Integrate the four equations only after both families have been
   shown integrable. The differentiated coefficients cancel pointwise
   where the probe can be nonzero. -/
private theorem sum_probe_ibp
    {ψ : Model 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (f : Fin 4 → Model 4) (g : Fin 4 → Model 4 → ℝ)
    (hg : ∀ i, ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ (g i) z)
    (hdiv : ∀ z ∈ tsupport ψ, (∑ i, fderiv ℝ (g i) z (f i)) = 0) :
    let u := fun (i : Fin 4) (z : Model 4) => fderiv ℝ ψ z (f i) * g i z;
    let H := fun z => ∑ i, u i z;
    Integrable H volume ∧ Function.support H ⊆ tsupport ψ ∧ (∫ z, H z) = 0 ∧
    ∀ i, Integrable (u i) volume := by
  intro u H
  let v := fun (i : Fin 4) (z : Model 4) => ψ z * fderiv ℝ (g i) z (f i)
  have hparts (i : Fin 4) :
      Integrable (u i) volume ∧ Integrable (v i) volume ∧
      (∫ z, v i z) = -(∫ z, u i z) :=
    probe_ibp_on_support hψ hK (hg i) (f i)
  have hu (i : Fin 4) : Integrable (u i) volume := (hparts i).1
  have hv (i : Fin 4) : Integrable (v i) volume := (hparts i).2.1
  have hrev (i : Fin 4) : (∫ z, u i z) = -(∫ z, v i z) := by
    rw [(hparts i).2.2, neg_neg]
  have hInt : Integrable H volume :=
    integrable_finsetSum Finset.univ fun i _ => hu i
  have hsupport : Function.support H ⊆ tsupport ψ := by
    intro z hz
    by_contra hnot
    apply hz
    have hzero : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    simp [H, u, hzero]
  have hsum (z : Model 4) : (∑ i : Fin 4, v i z) = 0 := by
    change (∑ i : Fin 4, ψ z * fderiv ℝ (g i) z (f i)) = 0
    rw [← Finset.mul_sum]
    by_cases hz : z ∈ tsupport ψ
    · rw [hdiv z hz, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hmoment : (∫ z, H z) = 0 := by
    calc
      (∫ z, H z) = ∑ i : Fin 4, ∫ z, u i z :=
        integral_finsetSum Finset.univ (fun i _ => hu i)
      _ = ∑ i : Fin 4, -(∫ z, v i z) := by
        exact Finset.sum_congr rfl (fun i _ => hrev i)
      _ = -(∑ i : Fin 4, ∫ z, v i z) := by rw [Finset.sum_neg_distrib]
      _ = -(∫ z, ∑ i : Fin 4, v i z) := by
        rw [integral_finsetSum Finset.univ (fun i _ => hv i)]
      _ = 0 := by simp only [hsum, integral_zero, neg_zero]
  exact ⟨hInt, hsupport, hmoment, hu⟩

/- A single fixed family f suffices here. Each g i is read using
   exactly the triple that will occur in the physical trace. -/
private theorem local_exterior_moment
    {U : Set (Model 4)} (hU : IsOpen U)
    {A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A U)
    {ψ : Model 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) (f : Fin 4 → Model 4) :
    let g := fun (i : Fin 4) (z : Model 4) => extDeriv A z (orientedTriple f i);
    let h := fun z => ∑ i : Fin 4, fderiv ℝ ψ z (f i) * g i z;
    Integrable h volume ∧ Function.support h ⊆ tsupport ψ ∧ (∫ z, h z) = 0 ∧
    ∀ i, Integrable (fun z => fderiv ℝ ψ z (f i) * g i z) volume := by
  intro g h
  have hlocal (z : Model 4) (hz : z ∈ tsupport ψ) :
      ContDiffAt ℝ ∞ A z :=
    hA.contDiffAt (hU.mem_nhds (hsub hz))
  have hg (i : Fin 4) (z : Model 4) (hz : z ∈ tsupport ψ) :
      ContDiffAt ℝ ∞ (g i) z :=
    exterior_coefficient_smooth_at (hlocal z hz) (orientedTriple f i)
  have hdiv (z : Model 4) (hz : z ∈ tsupport ψ) :
      (∑ i : Fin 4, fderiv ℝ (g i) z (f i)) = 0 :=
    directional_sum_vanishes_at (hlocal z hz) f
  exact sum_probe_ibp hψ hK f g hg hdiv

/-- The compact scalar probe uses the derivative of the pullback in
    the chart at p throughout its support. Volume is Euclidean chart
    volume, with all four signed terms separately integrable. -/
theorem every_compact_scalar_probe_annihilates_the_same_chart_cyclic_derivative :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let _Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let c : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (c i)];
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.target →
        let L := fun z => fderiv ℝ ψ z;
        let h := fun z => ∑ i : Fin 4, L z (b i) * W (extDeriv A z) b i;
        Integrable h volume ∧ Function.support h ⊆ tsupport ψ ∧ (∫ z, h z) = 0 ∧
        ∀ i : Fin 4, Integrable (fun z => L z (b i) * W (extDeriv A z) b i) volume := by
  classical
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro _Dref β T hT p e E A b a d c W ψ hψ hK hsub L h
  have hA : ContDiffOn ℝ ∞ A e.target :=
    (scalar_chart_pullback_has_its_actual_cyclic_jet G g β hT p).1
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  exact local_exterior_moment hopen hA hψ hK hsub b

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let _Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let c : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (c i)];
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.target →
        let L := fun z => fderiv ℝ ψ z;
        let h := fun z => ∑ i : Fin 4, L z (b i) * W (extDeriv A z) b i;
        Integrable h volume ∧ Function.support h ⊆ tsupport ψ ∧ (∫ z, h z) = 0 ∧
        ∀ i : Fin 4, Integrable (fun z => L z (b i) * W (extDeriv A z) b i) volume := every_compact_scalar_probe_annihilates_the_same_chart_cyclic_derivative

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative
