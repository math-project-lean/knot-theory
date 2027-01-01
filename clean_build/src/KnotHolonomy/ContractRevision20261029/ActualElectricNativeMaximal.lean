import KnotHolonomy.ContractRevision20261029.ActualElectricNativeGreen
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeSliceCore
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

set_option maxRecDepth 8192

/-! Admission of the SAME actual electric field and BOTH native Hessian
outputs to the maximal graph of the SAME original closed native Hessian.
The graph is the original adjoint graph; no self-adjoint extension or
spectral gap is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualElectricNativeGreen

section FiniteHilbert
variable {X Y I : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [Fintype I]
  (mu : Measure X)

private theorem piLp_norm_le_sum (v : PiLp 2 (fun _ : I => Y)) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have he : v = ∑ i, PiLp.single 2 i (v i) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sum,PiLp.ofLp_single,Finset.univ_sum_single]
  calc
    ‖v‖ = ‖∑ i, PiLp.single 2 i (v i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖PiLp.single (β := fun _ : I => Y) 2 i (v i)‖ :=
      norm_sum_le Finset.univ (fun i => PiLp.single (β := fun _ : I => Y) 2 i (v i))
    _ = _ := by simp only [PiLp.norm_single]

/-- Finite genuine Hilbert-coordinate L2 limits determine the whole
L2 limit, using the original PiLp norm. -/
theorem piLp_L2_tendsto_of_coordinates
    (f : ℕ → X → PiLp 2 (fun _ : I => Y)) (g : X → PiLp 2 (fun _ : I => Y))
    (hf : ∀ n, MemLp (f n) 2 mu) (hg : MemLp g 2 mu)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm ((fun x => f n x i)-(fun x => g x i)) 2 mu)
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n-g) 2 mu) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => ∑ i, eLpNorm ((fun x => f n x i)-(fun x => g x i)) 2 mu)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun (i : I) _ => hlim i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
  intro n
  let a : I → X → ℝ := fun i x => ‖f n x i-g x i‖
  have hnorm : eLpNorm (f n-g) 2 mu ≤ eLpNorm (∑ i, a i) 2 mu := by
    apply eLpNorm_mono_real ((hf n).sub hg).aestronglyMeasurable
    intro x
    simpa only [a,Pi.sub_apply,Finset.sum_apply,PiLp.sub_apply] using piLp_norm_le_sum (f n x-g x)
  refine hnorm.trans ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact eLpNorm_norm _ (((hf n).eval_piLp i).sub (hg.eval_piLp i)).aestronglyMeasurable
end FiniteHilbert

section SmoothGraph
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- For each actual smooth electric slice the original L2 admissions
are enough for its literal full Hessian pair to lie in the original
maximal graph. These admissions will be supplied from the SAME core. -/
theorem nativeElectricSmooth_mem_adjoint_graph
    (alpha : ConeSmoothOneForm K HilbertSU2)
    (hvalue : NativeMemL2 K nu z0 (smoothNativeField K (0,alpha)))
    (houtput : NativeMemL2 K nu z0 (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0,alpha)))) :
    (toH K nu z0 (smoothNativeField K (0,alpha)) hvalue,
      toH K nu z0 (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0,alpha))) houtput) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph := by
  apply (nativeClosedConeHessian_adjoint_graph_iff_core K hnu z0 A hA hreg _ _).mpr
  intro v
  change inner ℝ (toH K nu z0 (smoothNativeField K (0,alpha)) hvalue)
      (toH K nu z0 (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg v.val))
        (compactHessian_output_memL2 K hnu z0 A hA hreg v.val v.property)) =
    inner ℝ (toH K nu z0 (smoothNativeField K
        (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0,alpha))) houtput)
      (toH K nu z0 (smoothNativeField K v.val) (smoothNativeField_memL2 K hnu z0 v.val v.property))
  rw [toH_inner K hnu.ne',toH_inner K hnu.ne']
  exact (nativeElectricSmooth_Green_compact_test K hnu z0 A hA hreg alpha v.val v.property).2.2.symm

/-- The literal maximal graph retains the same L2 limits of original
smooth electric values and their full original Hessian outputs. -/
theorem nativeElectricSmooth_limit_mem_adjoint_graph
    (alpha : ℕ → ConeSmoothOneForm K HilbertSU2)
    (hvalue : ∀ N, NativeMemL2 K nu z0 (smoothNativeField K (0,alpha N)))
    (houtput : ∀ N, NativeMemL2 K nu z0 (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0,alpha N))))
    (x y : H K nu)
    (hx : Tendsto (fun N => toH K nu z0 (smoothNativeField K (0,alpha N)) (hvalue N)) atTop (𝓝 x))
    (hy : Tendsto (fun N => toH K nu z0 (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z0 A hA hreg (0,alpha N))) (houtput N)) atTop (𝓝 y)) :
    (x,y) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph := by
  let T := nativeClosedConeHessian K hnu z0 A hA hreg
  have hclosed : IsClosed (T†.graph : Set (H K nu × H K nu)) :=
    LinearPMap.adjoint_isClosed (nativeClosedConeHessian_dense_domain K hnu z0 A hA hreg)
  exact hclosed.mem_of_tendsto (hx.prodMk_nhds hy) (Filter.Eventually.of_forall (fun N =>
    nativeElectricSmooth_mem_adjoint_graph K hnu z0 A hA hreg (alpha N) (hvalue N) (houtput N)))
end SmoothGraph

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualTensorElectricSlice ActualWeakElectricTimeEvolution
open ActualWeakElectricHessianCore ActualWeakElectricFullHessianCore ActualElectricNativeSliceCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The original actual electric one-form, with its zero scalar INPUT. -/
def actualWeakNativeElectricField
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (side : Bool) (t : Completion.PositiveTime) : NativeField (ASDGeometry.endKnot (K := K) side) :=
  fun x => (0,nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side t x)

/-- The native field with the proved scalar and one-form OUTPUTS of the
SAME original Hessian. Original fiber reconstruction is used only to
express those proved coefficients in the original native Hilbert carrier. -/
def actualWeakNativeElectricHessianField
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    NativeField (ASDGeometry.endKnot (K := K) side) :=
  fun x => fiberReconstruct (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x
    (WithLp.toLp 2 (Fin.cases (actualWeakElectricDivergence S hS hAbelian u z0 side (x,t))
      (fun i => actualWeakElectricCurlComponent S hS hAbelian u z0 side i (x,t))))

theorem actualWeakNativeElectricField_coordinate
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricField S hS u side t) x j =
      Fin.cases (0 : HilbertSU2) (fun i => actualWeakElectricComponent S hS u z0 side i (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> exact (actualWeakElectricComponent_eq_native S hS u z0 side _ (x,t)).symm

theorem actualWeakNativeElectricHessianField_coordinate
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t) x j =
      Fin.cases (actualWeakElectricDivergence S hS hAbelian u z0 side (x,t))
        (fun i => actualWeakElectricCurlComponent S hS hAbelian u z0 side i (x,t)) j := by
  change (fiberCoordinates _ _ _ x (fiberReconstruct _ _ _ x _)) j = _
  rw [fiberCoordinates_reconstruct _ (Nat.cast_ne_zero.mpr hS.metric.1.ne')]

theorem actualCoreNativeElectricField_coordinate
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t)) x j =
      Fin.cases (0 : HilbertSU2)
        (fun i => actualElectricCoreReadout S hS b z0 side (Sum.inl i) (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> exact actualTensorElectricSlice_frame S b.val.val z0 side t x _

theorem actualCoreNativeElectricHessianField_coordinate
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2
        (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side t))) x j =
      Fin.cases (actualElectricCoreReadout S hS b z0 side (Sum.inr none) (x,t))
        (fun i => actualElectricCoreReadout S hS b z0 side (Sum.inr (some i)) (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- The SAME actual electric field lies in the maximal domain of the
SAME original native closed Hessian on almost every original time slice.
Its graph output contains the proved scalar divergence and native curl.
All L2 admissions are derived here from the original common core; no
domain, regularity, scalar-constraint or gap assumption is added. -/
theorem actualWeakElectric_native_maximal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val ∧
      ∃ hvalue : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricField S hS u side t),
      ∃ houtput : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t),
      (toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricField S hS u side t) hvalue,
        toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t) houtput) ∈
        (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
          (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
  obtain ⟨b,hb⟩ := actualWeakCurvature_exists_same_electric_slice_native_core S hS hAbelian u
  obtain ⟨s,hs,hseq⟩ := hb z0 side
  filter_upwards [hseq] with t ht
  let Kside := ASDGeometry.endKnot (K := K) side
  have hnu : (0 : ℝ) < nu := Nat.cast_pos.mpr hS.metric.1
  let mu := patchedConeMeasure Kside (nu : ℝ)
  let U := actualWeakNativeElectricField S hS u side t
  let V := actualWeakNativeElectricHessianField S hS hAbelian u z0 side t
  let alpha := fun N => actualTensorElectricSmoothSlice S
    (b (s N)).val.val (b (s N)).val.property.1 side t
  let B := nativeConeExtendedHessian Kside hnu.ne' z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let Uc := fun N => smoothNativeField Kside (0,alpha N)
  let Vc := fun N => smoothNativeField Kside (B (0,alpha N))
  let coordinates := fieldCoordinates Kside (nu : ℝ) z0
  have hUc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Uc N) x j = Fin.cases (0 : HilbertSU2)
        (fun i => actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inl i) (x,t)) j :=
    actualCoreNativeElectricField_coordinate S hS (b (s N)) z0 side t x j
  have hVc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Vc N) x j =
        Fin.cases (actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inr none) (x,t))
          (fun i => actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inr (some i)) (x,t)) j :=
    actualCoreNativeElectricHessianField_coordinate S hS (b (s N)) z0 side t x j
  have hU (x : Complement Kside) (j : Fin 4) : coordinates U x j = Fin.cases (0 : HilbertSU2)
      (fun i => actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inl i) (x,t)) j :=
    actualWeakNativeElectricField_coordinate S hS u z0 side t x j
  have hV (x : Complement Kside) (j : Fin 4) : coordinates V x j =
      Fin.cases (actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inr none) (x,t))
        (fun i => actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inr (some i)) (x,t)) j :=
    actualWeakNativeElectricHessianField_coordinate S hS hAbelian u z0 side t x j
  have hu : MemLp (coordinates U) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hU]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact MemLp.zero
    · exact (ht.2 (Sum.inl i)).1
  have hv : MemLp (coordinates V) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hV]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).1
    · exact (ht.2 (Sum.inr (some i))).1
  have huc (N : ℕ) : MemLp (coordinates (Uc N)) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hUc]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact MemLp.zero
    · exact (ht.2 (Sum.inl i)).2.1 N
  have hvc (N : ℕ) : MemLp (coordinates (Vc N)) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hVc]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).2.1 N
    · exact (ht.2 (Sum.inr (some i))).2.1 N
  have hlimu (j : Fin 4) : Tendsto (fun N => eLpNorm
      ((fun x => coordinates (Uc N) x j)-(fun x => coordinates U x j)) 2 mu) atTop (𝓝 0) := by
    simp only [hUc,hU]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cases_zero,sub_self,eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · exact (ht.2 (Sum.inl i)).2.2
  have hlimv (j : Fin 4) : Tendsto (fun N => eLpNorm
      ((fun x => coordinates (Vc N) x j)-(fun x => coordinates V x j)) 2 mu) atTop (𝓝 0) := by
    simp only [hVc,hV]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).2.2
    · exact (ht.2 (Sum.inr (some i))).2.2
  have hlu : Tendsto (fun N => toH Kside (nu : ℝ) z0 (Uc N) (huc N))
      atTop (𝓝 (toH Kside (nu : ℝ) z0 U hu)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N => coordinates (Uc N)) huc (coordinates U) hu).mpr
    exact piLp_L2_tendsto_of_coordinates mu _ _ huc hu hlimu
  have hlv : Tendsto (fun N => toH Kside (nu : ℝ) z0 (Vc N) (hvc N))
      atTop (𝓝 (toH Kside (nu : ℝ) z0 V hv)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N => coordinates (Vc N)) hvc (coordinates V) hv).mpr
    exact piLp_L2_tendsto_of_coordinates mu _ _ hvc hv hlimv
  have hmem := nativeElectricSmooth_limit_mem_adjoint_graph Kside hnu z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    alpha huc hvc (toH Kside (nu : ℝ) z0 U hu) (toH Kside (nu : ℝ) z0 V hv) hlu hlv
  trace "actual native maximal: original graph limit supplied"
  exact ⟨ht.1,hu,hv,hmem⟩

#print axioms piLp_L2_tendsto_of_coordinates
#print axioms nativeElectricSmooth_mem_adjoint_graph
#print axioms nativeElectricSmooth_limit_mem_adjoint_graph
#print axioms actualWeakElectric_native_maximal_ae
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal
end
