import KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureLocalFrame

/-!
The original native complex-line Cartan scalar is smooth on genuine
smooth pairs of tangent vectors along any smooth base map. The scalar
is also represented by the actual alternating tangent-bilinear tensor.
These assertions are derived from the proved fixed local-frame formula.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureRegularity
open NativeComplexGlobalFrame NativeComplexConnectionLocality NativeCartanTangentTensor
open NativeComplexCurvatureLocalFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  (b : CovariantDerivative I ℂ V) [b.ContMDiffCovariantDerivative ∞]

def scalarCurvatureTensor (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℂ := by
  let B := cartanTensor I b (smoothFrame_contMDiff I (V := V) p) p
  let L := (lineCoordinates (V := V) p).toLinearMap.restrictScalars ℝ
  let A : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℂ :=
    { toFun := fun u => L.comp (B u).toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact A.toContinuousBilinearMap

omit [I.Boundaryless] in
theorem scalarCurvatureTensor_apply (p : M) (u v : TangentSpace I p) :
    scalarCurvatureTensor I b p u v = scalarCurvature I b p u v :=
  (scalarCurvature_eq_smoothFrame I b p u v).symm

omit [I.Boundaryless] in
theorem scalarCurvatureTensor_self (p : M) (u : TangentSpace I p) :
    scalarCurvatureTensor I b p u u = 0 := by
  change lineCoordinates (V := V) p
    (cartanTensor I b (smoothFrame_contMDiff I (V := V) p) p u u) = 0
  rw [cartanTensor_self, map_zero]

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  [TopologicalSpace N] [ChartedSpace H' N]

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
theorem scalarCurvature_evaluation_smooth (hC : GlobalComplexLeibniz I b)
    {g : N → M} (hg : ContMDiff J I ∞ g)
    (v w : ∀ q : N, TangentSpace I (g q))
    (hv : ContMDiff J I.tangent ∞ (fun q => (⟨g q, v q⟩ : TangentBundle I M)))
    (hw : ContMDiff J I.tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle I M))) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun q => scalarCurvature I b (g q) (v q) (w q)) := by
  intro q
  let x := g q
  let e := trivializationAt ℂ V x
  have ht := smoothFrame_contMDiff I (V := V) x
  have hB := (cartanTensor_smooth I b ht).comp hg
  have hvalue := (hB.clm_bundle_apply hv).clm_bundle_apply hw
  have hc := (Bundle.contMDiffAt_totalSpace (IB := I)).mp (hvalue q)
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [(hg q).continuousAt.eventually (scalarCurvature_localFrame I b hC x),
    (hg q).continuousAt.eventually
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ℂ V x))]
    with z hz hze
  rw [hz (v z) (w z), Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hze]

end KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureRegularity
