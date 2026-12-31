import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsNativeSelfDualProjection

universe u

open scoped Matrix

open private projectedRead projectedRead_row projectedRead_memLp
  projectProduct projectProduct_ae projectProductLinear_norm metricOrientationSign_norm
  alternateForm_of_alternating swap_tensor_smooth alternate_tensor_orbifold
  restrictCoreProjection projectProduct_preserves_readout original_weak_selfdual_readout
  from KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace

open private dualOrderedPair prependToPair prependToPair_surj literalAppendPair literalAppendPair_eq
  metricOrientationSign alternateForm alternateTensorCLM alternateTensor_value swap_pair_value
  actualTangentNorm actualTangentNormed actualTangentFinite
  from KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

attribute [local instance] actualTangentNorm actualTangentNormed actualTangentFinite

set_option linter.style.haveILetI false in
private theorem original_projected_core_from_orientation_sign
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions) :
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let m := S.order - 2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  ∀ (hMeas : AEMeasurable (metricOrientationSign G) μ),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
    let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
    ∀ (a : Core), ∃ b : Core,
      projectProduct hMeas (metricOrientationSign_norm G) m ASDDomains.coefficientDimension
        (mapCore a) = mapCore b ∧
      b.val.val = (fun q => (ASDClosedGraph.selfDualPart E g
        (fun q' => alternateForm (a.val.val q')) q).toContinuousMultilinearMap) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let μ := S.measure
  let m := S.order - 2
  let r := ASDDomains.coefficientDimension
  let b₀ := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro hMeas a
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
  let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2
  let read (T : Tensor) (k : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b₀ (fun _ => 1) T k
  let asTensor (F : ASDClosedGraph.TwoForm E) : Tensor := fun q => (F q).toContinuousMultilinearMap
  let plus := ASDClosedGraph.selfDualPart E g
  let alt (T : Tensor) : ASDClosedGraph.TwoForm E := fun q => alternateForm (T q)
  let s := metricOrientationSign G
  let hS := metricOrientationSign_norm G
  change ∃ b : Core, projectProduct hMeas hS m r (mapCore a) = mapCore b ∧
    b.val.val = asTensor (plus (alt a.val.val))
  let T : Tensor := a.val.val
  let hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := a.val.property.1
  let F := alt T
  let V := asTensor (plus F)
  have hAltSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (asTensor F) :=
    swap_tensor_smooth E J T hT
  have hAltOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (asTensor F) :=
    alternate_tensor_orbifold E S.atlas T a.property
  have hPub :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hGeom F
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V :=
    hPub.2.1 hAltSmooth
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 V := hPub.2.2 hAltOrb
  have hAltValue (q : P) (X Y : TangentSpace (𝓡 4) q) :
      F q ![X,Y] = (1/2 : ℝ) • (T q ![X,Y] - T q ![Y,X]) := by
    change alternateTensorCLM (T q) ![X,Y] = _
    rw [alternateTensor_value, swap_pair_value]
  have hRead (k : ℕ) (q : P) :
      read V k q = projectedRead (s q) k r (read T k q) := by
    apply (WithLp.equiv _ _).injective
    funext z
    obtain ⟨w,i,j,hw⟩ := prependToPair_surj k z.1
    let l := z.2
    have hz : z = (prependToPair k w i j,l) := Prod.ext hw rfl
    rw [hz]
    change (read V k q).ofLp (prependToPair k w i j,l) =
      (projectedRead (s q) k r (read T k q)).ofLp (prependToPair k w i j,l)
    rw [projectedRead_row]
    have h := OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout.the_same_original_covariant_jet_reads_the_actual_self_dual_projection
      S T F hT hAltValue hSmooth k q w i j l
    let t := (read T k q).ofLp
    let a (a b : Fin 4) := (1/2 : ℝ) *
      (t (literalAppendPair k w a b,l) - t (literalAppendPair k w b a,l))
    let d := dualOrderedPair (i,j)
    change (read V k q).ofLp (literalAppendPair k w i j,l) =
      (1/2 : ℝ) * (a i j + s q * a d.1 d.2) at h
    unfold a t at h
    simpa only [literalAppendPair_eq] using h
  have hFin (j : Fin (m+1)) : MemLp (read V j.val) 2 μ := by
    let v := (a.val.property.2 j).toLp (read T j.val)
    refine MemLp.ae_eq ?_ (projectedRead_memLp hMeas hS j.val r v)
    have hv : (fun q => v q) =ᵐ[μ] read T j.val :=
      (a.val.property.2 j).coeFn_toLp
    filter_upwards [hv] with q hq
    exact (congrArg (projectedRead (s q) j.val r) hq).trans (hRead j.val q).symm
  let b : Core := ⟨⟨V,hSmooth,hFin⟩,hOrb⟩
  refine ⟨b,?_ ,rfl⟩
  apply (WithLp.equiv _ _).injective
  funext j
  apply Lp.ext
  have hA : (fun q => (mapCore a).ofLp j q) =ᵐ[μ] read T j.val :=
    (a.val.property.2 j).coeFn_toLp
  have hB : (fun q => (mapCore b).ofLp j q) =ᵐ[μ] read V j.val := (hFin j).coeFn_toLp
  filter_upwards [projectProduct_ae hMeas hS m r (mapCore a) j,hA,hB] with q hp ha hb
  exact hp.trans ((congrArg (projectedRead (s q) j.val r) ha).trans ((hRead j.val q).symm.trans hb.symm))

set_option linter.style.haveILetI false in
/-- Almost-everywhere measurability of the scalar orientation sign suffices for the
same bounded native self-dual projection on the original physical curvature realization. -/
theorem the_orientation_sign_gives_the_same_bounded_native_selfdual_projection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  AEMeasurable (fun q : P =>
    if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1) μ →
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let asTensor := fun (F : TForm) (q : P) => (F q).toContinuousMultilinearMap;
  let plus := fun (F : TForm) => ASDClosedGraph.selfDualPart E g F;
  let Jet := ASDDomains.JetSpace μ 2 (m-2);
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 2 (m-2);
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 (m-2);
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (m-2);
  ∀ (Y : Submodule ℝ Jet) (hY : (Y : Set Jet) = Native),
    let enc (x : Y) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 (m-2) :=
      ⟨x.val, by
        change x.val ∈ Native
        rw [← hY]
        exact x.property⟩;
    let Phys := fun (x : Y) (F : TForm) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1)
        (enc x) (asTensor F);
    ∃ proj : Y →L[ℝ] Y,
      ‖proj‖ ≤ 1 ∧
      (∀ (x : Y) (a : Core) (F : TForm), x.val = coreJet a →
        a.val.val = asTensor F →
        ∃ b : Core, (proj x).val = coreJet b ∧ b.val.val = asTensor (plus F)) ∧
      ∀ (x : Y) (F : TForm), Phys x F → Phys (proj x) (plus F) := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let A := S.reference.val.val
  let μ := S.measure
  let m := S.order - 2
  let r := ASDDomains.coefficientDimension
  let b₀ := ASDDomains.coefficientBasis
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro hν hGeom hSign Y hY
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A D 2 m
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ A D 2 m
  change (Y : Set (ASDDomains.JetSpace μ 2 m)) = Native at hY
  let mapCore := ASDDomains.jetMap E J S.atlas g μ A D 2 m
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) 2
  let asTensor (F : ASDClosedGraph.TwoForm E) : Tensor := fun q => (F q).toContinuousMultilinearMap
  let plus := ASDClosedGraph.selfDualPart E g
  let alt (T : Tensor) : ASDClosedGraph.TwoForm E := fun q => alternateForm (T q)
  have hMeas : AEMeasurable (metricOrientationSign G) μ := hSign
  let s := metricOrientationSign G
  let hS := metricOrientationSign_norm G
  let P₀ := projectProduct hMeas hS m r
  have hCore (a : Core) :
      ∃ b : Core, P₀ (mapCore a) = mapCore b ∧ b.val.val = asTensor (plus (alt a.val.val)) :=
    original_projected_core_from_orientation_sign S hν hGeom hMeas a
  have hY' : (Y : Set (ASDDomains.JetSpace μ 2 m)) = closure (Set.range mapCore) := hY
  obtain ⟨proj,hNorm,hVal⟩ := restrictCoreProjection mapCore Y hY' P₀
    (fun z => projectProductLinear_norm hMeas hS m r z)
    (fun a => by
      obtain ⟨b,hb,_⟩ := hCore a
      exact ⟨b,hb⟩)
  refine ⟨proj, hNorm, ?_, ?_⟩
  · intro x a F hx hF
    obtain ⟨b,hb,hbF⟩ := hCore a
    refine ⟨b,?_,?_⟩
    · change (proj x).val = mapCore b
      change x.val = mapCore a at hx
      rw [hVal x,hx,hb]
    · change a.val.val = asTensor F at hF
      have hAlt : alt a.val.val = F := by
        rw [hF]
        funext q
        exact alternateForm_of_alternating (F q)
      rw [hbF,hAlt]
  · intro x F hPhys
    let atZero (T : Tensor) :=
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b₀ (fun _ => 1) T
    have hPhys' : atZero (asTensor F) =ᵐ[μ] (fun q => x.val.ofLp 0 q) := by
      simpa only [ASDDomains.PhysicalRealization, ASDDomains.zeroJet, one_smul] using hPhys
    have hPlus (q : P) :
        atZero (asTensor (plus F)) q = projectedRead (s q) 0 r (atZero (asTensor F) q) := by
      exact original_weak_selfdual_readout E J g F q
    have hOutput := projectProduct_preserves_readout hMeas hS m r x.val
      (atZero (asTensor F)) (atZero (asTensor (plus F))) hPhys' hPlus
    simp only [ASDDomains.PhysicalRealization,ASDDomains.zeroJet,one_smul]
    change atZero (asTensor (plus F)) =ᵐ[μ] (fun q => (proj x).val.ofLp 0 q)
    rw [hVal x]
    exact hOutput

#print axioms the_orientation_sign_gives_the_same_bounded_native_selfdual_projection

end KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsNativeSelfDualProjection
