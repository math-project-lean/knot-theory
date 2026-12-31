import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative

def ExpectedWholeB2345 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := Model 3
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    ∀ (a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ),
      let T := fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      CovariantSobolev.SmoothTensor ℝ T →
      ∀ q : P,
        let ext := extChartAt (𝓡 3) q
        let x := ext q
        let coeff : E → E →L[ℝ] ℝ := fun z =>
          (a (ext.symm z)).comp (mfderiv 𝓘(ℝ,E) (𝓡 3) ext.symm z)
        let b := EuclideanSpace.basisFun (Fin 3) ℝ
        let jet := fun v w : TangentSpace (𝓡 3) q =>
          CovariantSobolev.jetAt ℝ g D T 1 q ![v,w]
        ContDiffOn ℝ ∞ coeff ext.target ∧
        (∀ i j : Fin 3,
          jet (chartFrame q x i) (chartFrame q x j) =
            fderiv ℝ coeff x (b i) (b j) -
              ∑ o : Fin 3, CovariantSobolev.christoffel g q x o i j * coeff x (b o)) ∧
        ((∀ v w : E, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) ↔
          jet (e q 1) (e q 2) = jet (e q 2) (e q 1) ∧
          jet (e q 2) (e q 0) = jet (e q 0) (e q 2) ∧
          jet (e q 0) (e q 1) = jet (e q 1) (e q 0))

open CovariantSobolev
open FirstCovariantTensor TrivialTensorChartSmoothness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem spanning_of_explicit_sums {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin 3 → V) (h : ∀ v : V, ∃ c : Fin 3 → ℝ, (∑ i, c i • u i) = v) :
    Submodule.span ℝ (Set.range u) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨c, rfl⟩ := h v
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem symmetric_of_spanning {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] V →L[ℝ] ℝ) (u : Fin 3 → V)
    (hSpan : Submodule.span ℝ (Set.range u) = ⊤)
    (h : ∀ i j, A (u i) (u j) = A (u j) (u i)) :
    ∀ v w, A v w = A w v := by
  have hRow (i : Fin 3) : (A (u i)).toLinearMap = (A.flip (u i)).toLinearMap :=
    LinearMap.ext_on_range hSpan (h i)
  have hFull : A.toLinearMap = A.flip.toLinearMap := by
    apply LinearMap.ext_on_range hSpan
    intro i
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun (hRow i) w
  intro v w
  exact DFunLike.congr_fun (DFunLike.congr_fun hFull v) w

private theorem coordinate_field_smooth {K : Representative}
    (q : KnotHolonomy.Family.KnotComplement.Complement K) (u : Model 3) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, nativeChartCoordinateField (𝓡 3) q u y⟩ :
        TangentBundle (𝓡 3) (KnotHolonomy.Family.KnotComplement.Complement K))) q := by
  have hu : ContMDiffAt 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3).tangent ∞
      (fun z : Model 3 => (⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u⟩ :
        TangentBundle 𝓘(ℝ, Model 3) (Model 3))) (extChartAt (𝓡 3) q q) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 3) q))
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source q)) (by simp)

private theorem coordinate_field_chart_read {K : Representative}
    (q : KnotHolonomy.Family.KnotComplement.Complement K) (u z : Model 3)
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    chartVector q (nativeChartCoordinateField (𝓡 3) q u) z = u := by
  let ext := extChartAt (𝓡 3) q
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hvalue := DFunLike.congr_fun h u
  unfold chartVector
  dsimp only
  rw [nativeChartCoordinateField_inverseChart (𝓡 3) q u hz]
  exact hvalue

/-- The genuine chart coefficient derivative gives the original scalar curl rows. -/
theorem the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative :
    ExpectedWholeB2345 := by
  classical
  intro K n hn P E g D e a T hT q ext x coeff b jet
  have hq : q ∈ ext.source := mem_extChartAt_source q
  have hx : x ∈ ext.target := ext.map_source hq
  have hBack : ext.symm x = q := ext.left_inv hq
  have hCoeffValue (z : E) (i : Fin 3) :
      coeff z (b i) = a (ext.symm z) (chartFrame q z i) := rfl
  have hCoeffBasis (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => coeff z (b i)) ext.target :=
    (original_smooth_iff_chart ℝ T).mp hT q (fun _ : Fin 1 => i)
  have hCoeffSmooth : ContDiffOn ℝ ∞ coeff ext.target := by
    have hρ : coeff = fun z => ∑ i : Fin 3, coeff z (b i) • EuclideanSpace.proj (𝕜 := ℝ) i := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = ∑ i : Fin 3, v i • b i := by
        simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
      calc
        coeff z v = coeff z (∑ i : Fin 3, v i • b i) := congrArg (coeff z) hv
        _ = ∑ i : Fin 3, coeff z (v i • b i) := map_sum (coeff z) _ _
        _ = (∑ i : Fin 3, coeff z (b i) • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
          simp only [map_smul, sum_apply, smul_apply,
            smul_eq_mul]
          change (∑ i : Fin 3, v i * coeff z (b i)) = ∑ i : Fin 3, coeff z (b i) * v i
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hρ]
    apply ContDiffOn.sum
    intro i _
    exact (hCoeffBasis i).smul contDiffOn_const
  let X (i : Fin 3) : VectorField (n := 3) (M := P) := nativeChartCoordinateField (𝓡 3) q (b i)
  have hXChart (i : Fin 3) (z : E) (hz : z ∈ ext.target) :
      X i (ext.symm z) = chartFrame q z i :=
    nativeChartCoordinateField_inverseChart (𝓡 3) q (b i) hz
  have hXCenter (i : Fin 3) : X i q = chartFrame q x i :=
    (congrArg (fun z => (X i z : E)) hBack).symm.trans (hXChart i x hx)
  have hCenterCoeff (i : Fin 3) : coeff x (b i) = a q (chartFrame q x i) :=
    (hCoeffValue x i).trans (congrArg (fun p : P => a p (chartFrame q x i)) hBack)
  have hXRead (i : Fin 3) :
      chartVector q (X i) =ᶠ[𝓝 x] fun _ => b i := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
    exact coordinate_field_chart_read q (b i) z hz
  have hLC (i j : Fin 3) : leviCivitaFormula g (X j) (X i) q =
      ∑ o : Fin 3, christoffel g q x o i j • chartFrame q x o := by
    have hDeriv : fderiv ℝ (chartVector q (X j)) x = 0 := by
      rw [(hXRead j).fderiv_eq, fderiv_const_apply]
    have hBasis (i k : Fin 3) : (b i) k = if k = i then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    change (∑ o : Fin 3, (((fderiv ℝ (chartVector q (X j)) x)
          (chartVector q (X i) x)) o +
        ∑ s : Fin 3, ∑ t : Fin 3, christoffel g q x o s t *
          (chartVector q (X i) x) s * (chartVector q (X j) x) t) • chartFrame q x o) = _
    simp only [hDeriv, (hXRead i).eq_of_nhds, (hXRead j).eq_of_nhds,
      zero_apply, PiLp.zero_apply, zero_add, hBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hDiffCoeff : DifferentiableAt ℝ coeff x :=
    ((hCoeffSmooth x hx).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hx)).differentiableAt (by simp)
  let σ (j : Fin 3) (p : P) : ℝ := a p (X j p)
  have hScalarDerivative (i j : Fin 3) :
      mvfderiv (𝓡 3) (σ j) q (X i q) = fderiv ℝ coeff x (b i) (b j) := by
    have hSmooth : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (σ j) q :=
      (contMDiffAt_trivial_section_iff (𝓡 3) ℝ _ _).mp
        (chartComponent_smoothAt ℝ T hT q (fun _ : Fin 1 => j))
    have hScalar := chartScalar_directional q (σ j) (hSmooth.mdifferentiableAt (by simp)) (X i)
    have hNear : (fun z => σ j (ext.symm z)) =ᶠ[𝓝 x] fun z => coeff z (b j) := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
      exact (congrArg (a (ext.symm z)) (hXChart j z hz)).trans (hCoeffValue z j).symm
    change (fderiv ℝ (fun z => σ j (ext.symm z)) x) (chartVector q (X i) x) = _ at hScalar
    rw [hNear.fderiv_eq, (hXRead i).eq_of_nhds] at hScalar
    have hApply := fderiv_clm_apply hDiffCoeff
      (differentiableAt_const (c := b j) : DifferentiableAt ℝ (fun _ : E => b j) x)
    have hEval : fderiv ℝ (fun z => coeff z (b j)) x (b i) = fderiv ℝ coeff x (b i) (b j) := by
      rw [hApply, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
      exact (fderiv ℝ coeff x).flip_apply (b i) (b j)
    calc
      mvfderiv (𝓡 3) (σ j) q (X i q) =
          ((mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (σ j) q) (X i q) : ℝ) := rfl
      _ = fderiv ℝ (fun z => coeff z (b j)) x (b i) := hScalar.symm
      _ = fderiv ℝ coeff x (b i) (b j) := hEval
  have hTensor := firstTensor_full_value ℝ g D T hT q
  have hJet (i j : Fin 3) :
      jet (chartFrame q x i) (chartFrame q x j) =
        fderiv ℝ coeff x (b i) (b j) -
          ∑ o : Fin 3, christoffel g q x o i j * coeff x (b o) := by
    let Y : Fin 2 → VectorField (n := 3) (M := P) := ![X i, X j]
    have hY (k : Fin 2) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun p => (⟨p, Y k p⟩ : TangentBundle (𝓡 3) P)) q := by
      fin_cases k
      · exact coordinate_field_smooth q (b i)
      · exact coordinate_field_smooth q (b j)
    have hStep := (covariantStep_eq_firstTensor ℝ g D T hT q Y hY).trans
      (congrFun hTensor (fun k => Y k q))
    have hValue : (fun k => Y k q) = ![X i q, X j q] := by
      funext k
      fin_cases k <;> rfl
    rw [hValue] at hStep
    change _ = jet (X i q) (X j q) at hStep
    have hStepValue : covariantStep ℝ g D 1 (fun Y p => T p (fun k => Y k p)) Y q =
        mvfderiv (𝓡 3) (σ j) q (X i q) - a q (leviCivitaFormula g (X j) (X i) q) := by
      dsimp only [covariantStep]
      rw [Fin.sum_univ_one]
      rfl
    have hLower : a q (leviCivitaFormula g (X j) (X i) q) =
        ∑ o : Fin 3, christoffel g q x o i j * coeff x (b o) := by
      calc
        _ = a q (∑ o : Fin 3, christoffel g q x o i j • chartFrame q x o) :=
          congrArg (a q) (hLC i j)
        _ = ∑ o : Fin 3, a q (christoffel g q x o i j • chartFrame q x o) := map_sum (a q) _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro o _
          exact (map_smul (a q) _ _).trans (congrArg (fun v : ℝ =>
            christoffel g q x o i j * v) (hCenterCoeff o).symm)
    rw [← hXCenter i, ← hXCenter j, ← hStep, hStepValue, hScalarDerivative, hLower]
  refine ⟨hCoeffSmooth, hJet, ?_⟩
  let V := E
  let J : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℝ := firstTensor ℝ g D T hT q
  let linearize : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ℝ ≃L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ V (0 : Fin 1)).symm.toContinuousLinearEquiv
  let A : V →L[ℝ] V →L[ℝ] ℝ := linearize.toContinuousLinearMap.comp J.curryLeft
  have hA (v w : V) : A v w = jet v w := by
    have hCons : Fin.cons v (fun _ : Fin 1 => w) = ![v,w] := by
      funext k
      fin_cases k <;> rfl
    change J (Fin.cons v (fun _ : Fin 1 => w)) = jet v w
    rw [hCons]
    exact congrFun hTensor ![v,w]
  have hbSpan : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply spanning_of_explicit_sums
    intro v
    exact ⟨fun i => v i, by simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v⟩
  have hChartSpan : Submodule.span ℝ (Set.range (chartFrame q x)) = (⊤ : Submodule ℝ V) := by
    apply spanning_of_explicit_sums
    intro v
    let Y : VectorField (n := 3) (M := P) := fun _ => v
    exact ⟨fun i => (chartVector q Y x) i, chartFrame_reconstruct q Y x hx⟩
  have hFrameSpan : Submodule.span ℝ (Set.range (e q)) = (⊤ : Submodule ℝ V) := by
    apply spanning_of_explicit_sums
    intro v
    obtain ⟨c, hc⟩ := patchedConeFrameMap_surjective K hn 1 q v
    exact ⟨c, (patchedConeFrameMap_apply K (n : ℝ) 1 q c).symm.trans hc⟩
  have hSwap (i j : Fin 3) :
      (fderiv ℝ coeff x (b i) (b j) = fderiv ℝ coeff x (b j) (b i)) ↔
        A (chartFrame q x i) (chartFrame q x j) = A (chartFrame q x j) (chartFrame q x i) := by
    have hSym : (∑ o : Fin 3, christoffel g q x o i j * coeff x (b o)) =
        ∑ o : Fin 3, christoffel g q x o j i * coeff x (b o) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [ChartLeviCivita.christoffel_lower_symmetric g q x o i j]
    rw [hA, hA, hJet, hJet, hSym]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hAll := symmetric_of_spanning A (chartFrame q x) hChartSpan
      (fun i j => (hSwap i j).mp (h (b i) (b j)))
    exact ⟨by simpa only [hA] using hAll (e q 1) (e q 2),
      by simpa only [hA] using hAll (e q 2) (e q 0),
      by simpa only [hA] using hAll (e q 0) (e q 1)⟩
  · rintro ⟨h12,h20,h01⟩
    have hFrame (i j : Fin 3) : A (e q i) (e q j) = A (e q j) (e q i) := by
      rw [hA, hA]
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact h12 | exact h20 | exact h01 | exact h12.symm |
          exact h20.symm | exact h01.symm
    have hAll := symmetric_of_spanning A (e q) hFrameSpan hFrame
    exact symmetric_of_spanning (fderiv ℝ coeff x) b hbSpan
      (fun i j => (hSwap i j).mpr (hAll (chartFrame q x i) (chartFrame q x j)))

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormCurlIsItsActualChartDerivative
