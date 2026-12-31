import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives

universe u

set_option linter.style.haveILetI false

private def recordBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1030_BOUNDARY {stage} {← IO.monoMsNow}"
  stderr.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev EndCoordinates := Model 3 × ℝ

section ProductCoordinateCalculus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]

private theorem coordinate_inverse_differentials
    (e : OpenPartialHomeomorph M EndCoordinates)
    (he : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ e.symm e.target)
    (p : M) (hp : p ∈ e.source) :
    let A := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) e p;
    let B := mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) e.symm (e p);
    A ∘L B = ContinuousLinearMap.id ℝ EndCoordinates ∧
    B ∘L A = ContinuousLinearMap.id ℝ (Model 4) := by
  have hx := e.map_source hp
  have hA := ((he p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := ((hi (e p) hx).contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : (e.symm ∘ e : M → M) =ᶠ[𝓝 p] id := by
    have hn : ∀ᶠ y in 𝓝 p, y ∈ e.source := e.open_source.mem_nhds hp
    exact hn.mono fun _ hy => e.left_inv hy
  have hR : (e ∘ e.symm : EndCoordinates → EndCoordinates) =ᶠ[𝓝 (e p)] id := by
    have hn : ∀ᶠ y in 𝓝 (e p), y ∈ e.target := e.open_target.mem_nhds hx
    exact hn.mono fun _ hy => e.right_inv hy
  have hleft := hL.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp p hB hA, mfderiv_id] at hleft
  have hright := hR.mfderiv_eq (I := 𝓘(ℝ,EndCoordinates)) (I' := 𝓘(ℝ,EndCoordinates))
  have hA' : MDifferentiableAt (𝓡 4) 𝓘(ℝ,EndCoordinates) e (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact hA
  rw [mfderiv_comp (e p) hA' hB, e.left_inv hp, mfderiv_id] at hright
  exact ⟨hright, hleft⟩

private theorem smooth_constant_coordinate_section (v : EndCoordinates) :
    ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) := by
  have hp : ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates × EndCoordinates) ∞
      (fun x : EndCoordinates => (x,v)) := (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (𝓘(ℝ,EndCoordinates).prod 𝓘(ℝ,EndCoordinates))
      𝓘(ℝ,EndCoordinates).tangent ∞
      (fun y : ModelProd EndCoordinates EndCoordinates =>
        (⟨y.1,y.2⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) :=
    (tangentBundleModelSpaceDiffeomorph (I := 𝓘(ℝ,EndCoordinates)) (⊤ : ℕ∞)).symm.contMDiff
  rw [← modelWithCornersSelf_prod] at h
  exact h.comp hp

private theorem pullback_constant_coordinates_commute [IsManifold (𝓡 4) ∞ M]
    (e : M → EndCoordinates) (p : M)
    (he : ContMDiffAt (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e p) (v w : EndCoordinates) :
    _root_.VectorField.mlieBracket (𝓡 4)
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => v))
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => w)) p = 0 := by
  have hBracket : _root_.VectorField.mlieBracket 𝓘(ℝ,EndCoordinates)
      (fun _ : EndCoordinates => v) (fun _ : EndCoordinates => w) = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ, _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin]
    funext x
    simp [_root_.VectorField.lieBracket]
  let : IsManifold (𝓡 4) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [← _root_.VectorField.mpullback_mlieBracket
    ((smooth_constant_coordinate_section v) (e p) |>.mdifferentiableAt (by simp))
    ((smooth_constant_coordinate_section w) (e p) |>.mdifferentiableAt (by simp)) he (by simp),
    hBracket]
  simp [_root_.VectorField.mpullback]

private theorem scalar_germ_mvfderiv (p : M) {f h : M → ℝ} (he : f =ᶠ[𝓝 p] h) :
    mvfderiv (𝓡 4) f p = mvfderiv (𝓡 4) h p := by
  ext v
  exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))) v

end ProductCoordinateCalculus

private theorem end_vector_pair_with_time {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ e (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk))
      (v : EndCoordinates),
      D.metric.tensor (ASDGeometry.endPoint G e z hz)
        (ASDGeometry.endVector G e z hz v) (ASDGeometry.endVector G e z hz (0,1)) = v.2 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro e z ht hz v
  have h0 : ASDGeometry.endSpatialVector G e z hz (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD.1
  let b := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν
  have h := hD.2.2 e z ht hz v (0,1)
  change _ = v.2 * 1 + b.tensor (ASDGeometry.endBoundaryPoint G e z hz)
    (ASDGeometry.endSpatialVector G e z hz v) (ASDGeometry.endSpatialVector G e z hz (0,1)) at h
  rw [h0, map_zero, mul_one, add_zero] at h
  exact h

/-- The unchanged cylinder time vector has a globally smooth representative of its germ.
The product metric makes its self-covariant derivative vanish. -/
private theorem actual_end_time_field {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e z =>
      ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
    let g := S.metricData.metric;
    S.GeometryConditions → ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ p, p ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
    let q := ASDGeometry.endPoint G e z hz;
    ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) P)) ∧
      (∀ᶠ z' in 𝓝 z, ∃ hz' : off e z',
        X (ASDGeometry.endPoint G e z' hz') = ASDGeometry.endVector G e z' hz' (0,1)) ∧
      CovariantSobolev.leviCivitaFormula g X X q = 0 := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl off g hGeom e U hU hRegion z hz htz q
  obtain ⟨E,hEsource,hEtarget,hEread,hEinv,hE,hE'⟩ :=
    original_actual_end_region_has_smooth_partial_coordinates G e U hU hRegion z hz
  have hqE : q ∈ E.source := by
    rw [hEsource]
    exact (hRegion q).mpr ⟨z,hz,htz,rfl⟩
  let sp := chartAt (Model 3) z.1
  let tm := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨z.2⟩
  let C := sp.prod tm
  let A := E.trans C
  have hsp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sp sp.source := by
    exact contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := z.1)
  have hsp' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sp.symm sp.target := by
    simpa [sp, extChartAt_target, extChartAt_coe_symm, Function.comp_def] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) z.1)
  have htm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm tm.source :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).contMDiffOn
  have htmId (r : ℝ) (hr : r ∈ tm.target) :
      (Subtype.val ∘ tm.symm : ℝ → ℝ) =ᶠ[𝓝 r] id := by
    have hn : ∀ᶠ s in 𝓝 r, s ∈ tm.target := tm.open_target.mem_nhds hr
    exact hn.mono fun _ hs => tm.right_inv hs
  have htm'At (r : ℝ) (hr : r ∈ tm.target) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm.symm r :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen tm.symm r).mp
      (contMDiffAt_id.congr_of_eventuallyEq (htmId r hr))
  have htm' : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm.symm tm.target :=
    fun r hr => (htm'At r hr).contMDiffWithinAt
  have htmD (r : ℝ) (hr : r ∈ tm.target) :
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) tm.symm r = ContinuousLinearMap.id ℝ ℝ := by
    have hinc := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (tm.symm r)
    have hd := (htmId r hr).mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_comp r hinc.mdifferentiableAt ((htm'At r hr).mdifferentiableAt (by simp)),
      hinc.mfderiv, mfderiv_id] at hd
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hd v
  have hC : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,EndCoordinates) ∞ C C.source := by
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp.prodMap htm
  have hC' : ContMDiffOn 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel ∞ C.symm C.target := by
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp'.prodMap htm'
  have hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ A A.source :=
    (hC.comp (hE.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hAi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ A.symm A.target :=
    (hE'.comp (hC'.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hqA : q ∈ A.source := ⟨hqE, by
    change E q ∈ C.source
    rw [hEread z hz]
    exact ⟨mem_chart_source _ _, mem_univ _⟩⟩
  let lift (y v : EndCoordinates) : EndCoordinates :=
    (mfderiv (𝓡 3) (𝓡 3) sp.symm y.1 v.1, v.2)
  have hLiftD (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      mfderiv 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel C.symm y v = lift y v := by
    have h₁ := ((hsp' y.1 hy.1.1).contMDiffAt (sp.open_target.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    have h₂ := (htm'At y.2 hy.1.2).mdifferentiableAt (by simp)
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    have hr := DFunLike.congr_fun (mfderiv_prodMap h₁ h₂) v
    refine hr.trans ?_
    have ht := DFunLike.congr_fun (htmD y.2 hy.1.2) v.2
    exact Prod.ext rfl ht
  have hDom (y : EndCoordinates) (hy : y ∈ A.target) :
      1 < (C.symm y).2.val ∧ off e (C.symm y) := by
    have hh : C.symm y ∈ E.target := hy.2
    rw [hEtarget] at hh
    exact hh
  have endInvD (p : cyl) (hp : p ∈ E.target) (hoff : off e p) (v : EndCoordinates) :
      mfderiv Completion.ambientEndModel (𝓡 4) E.symm p v =
        ASDGeometry.endVector G e p hoff v := by
    obtain ⟨W,F,hW,hpW,hF,hFs,hFD⟩ := original_actual_end_has_same_complement_smooth_local_map G e p hoff
    have hm : E.symm =ᶠ[𝓝 p] F := by
      filter_upwards [(E.open_target.inter hW).mem_nhds ⟨hp,hpW⟩] with y hy
      have hoj : off e y := by
        change ASDGeometry.openEndMap e y ∉ range (Completion.surfaceMap disk)
        rw [← hF y hy.2]
        exact (F y).property
      exact (hEinv y hoj).trans (Subtype.ext (hF y hy.2).symm)
    exact (DFunLike.congr_fun (hm.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)) v).trans (hFD v)
  have hSymmRead (y : EndCoordinates) (hy : y ∈ A.target) : A.symm y =
      ASDGeometry.endPoint G e (C.symm y) (hDom y hy).2 :=
    hEinv _ (hDom y hy).2
  have hAinvVal (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm y v =
      ASDGeometry.endVector G e (C.symm y) (hDom y hy).2 (lift y v) := by
    have h₁ := ((hE' (C.symm y) hy.2).contMDiffAt (E.open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have h₂ := ((hC' y hy.1).contMDiffAt (C.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp y h₁ h₂) v
    change mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm y v = _ at hc
    refine hc.trans ?_
    change mfderiv Completion.ambientEndModel (𝓡 4) E.symm (C.symm y)
      (mfderiv 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel C.symm y v) = _
    rw [hLiftD y hy v]
    exact endInvD (C.symm y) hy.2 (hDom y hy).2 (lift y v)
  let X (v : EndCoordinates) := _root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) A (fun _ => v)
  have hXInv (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      X v p = (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (A p)) v := by
    have h := coordinate_inverse_differentials A hA hAi p hp
    change ((mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A p).inverse) v = _
    rw [ContinuousLinearMap.inverse_eq h.1 h.2]
    rfl
  have hXS (v : EndCoordinates) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P)) A.source := by
    intro p hp
    have h := coordinate_inverse_differentials A hA hAi p hp
    have hi := ContinuousLinearMap.IsInvertible.of_inverse h.1 h.2
    exact (((smooth_constant_coordinate_section v) (A p)).mpullback_vectorField_preimage
      ((hA p hp).contMDiffAt (A.open_source.mem_nhds hp)) hi (by simp)).contMDiffWithinAt
  let T := X (0,1)
  have hXP (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      X v (A.symm y) =
        ASDGeometry.endVector G e (C.symm y) (hDom y hy).2 (lift y v) := by
    rw [hXInv _ (A.map_target hy), A.right_inv hy]
    exact hAinvVal y hy v
  have hLiftTime (y : EndCoordinates) : lift y (0,1) = (0,1) := by
    simp [lift]
  have hPair (p : P) (hp : p ∈ A.source) (v : EndCoordinates) : g.tensor p (X v p) (T p) = v.2 := by
    let y := A p
    have hy := A.map_source hp
    have hpy : A.symm y = p := A.left_inv hp
    have h := end_vector_pair_with_time G S.metricData ν hGeom.metric e (C.symm y)
      (hDom y hy).1 (hDom y hy).2 (lift y v)
    have h1 := hXP y hy v
    have h2 := hXP y hy (0,1)
    rw [hLiftTime] at h2
    have hh : g.tensor (A.symm y) (X v (A.symm y)) (T (A.symm y)) = v.2 := by
      change _ = (lift y v).2
      rw [hSymmRead y hy]
      -- Restore the transported vector values after the dependent base point is rewritten.
      have h1' := h1
      have h2' := h2
      rw [hSymmRead y hy] at h1' h2'
      change g.tensor _ (X v _) (X (0,1) _) = _
      rw [h1', h2']
      exact h
    rw [hpy] at hh
    exact hh
  obtain ⟨Y,hY,hGerm⟩ := original_local_smooth_section_has_global_germ
    (F := Model 4) (V := TangentSpace (𝓡 4) (M := P))
    A.source A.open_source q hqA T (hXS (0,1))
  have hNear : (fun p => (Y p : Model 4)) =ᶠ[𝓝 q] (fun p => (T p : Model 4)) := hGerm
  have hComm (a b : EndCoordinates) :
      _root_.VectorField.mlieBracket (𝓡 4) (X a) (X b) q = 0 :=
    pullback_constant_coordinates_commute A q
      ((hA q hqA).contMDiffAt (A.open_source.mem_nhds hqA)) a b
  have hBracket₁ (a : EndCoordinates) :
      _root_.VectorField.mlieBracket (𝓡 4) Y (X a) q = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      hNear.mlieBracketWithin_vectorField_eq_nhds (I := 𝓡 4) (s := univ) EventuallyEq.rfl,
      _root_.VectorField.mlieBracketWithin_univ]
    exact hComm (0,1) a
  have hBracket₂ (a : EndCoordinates) :
      _root_.VectorField.mlieBracket (𝓡 4) (X a) Y q = 0 := by
    have hXeq : (fun p => (X a p : Model 4)) =ᶠ[𝓝 q] (fun p => (X a p : Model 4)) :=
      EventuallyEq.rfl
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      hXeq.mlieBracketWithin_vectorField_eq_nhds (I := 𝓡 4) (s := univ) hNear,
      _root_.VectorField.mlieBracketWithin_univ]
    exact hComm a (0,1)
  have hBracketYY : _root_.VectorField.mlieBracket (𝓡 4) Y Y q = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      hNear.mlieBracketWithin_vectorField_eq_nhds (I := 𝓡 4) (s := univ) hNear,
      _root_.VectorField.mlieBracketWithin_univ]
    exact hComm (0,1) (0,1)
  have hYDiff := (hY q).mdifferentiableAt (by simp)
  have hPairY (a : EndCoordinates) :
      (fun p => g.tensor p (X a p) (Y p)) =ᶠ[𝓝 q] fun _ => a.2 := by
    filter_upwards [A.open_source.mem_nhds hqA, hNear] with p hp he
    change Y p = T p at he
    rw [he]
    exact hPair p hp a
  have hPairYY : (fun p => g.tensor p (Y p) (Y p)) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [A.open_source.mem_nhds hqA, hNear] with p hp he
    change Y p = T p at he
    rw [he]
    exact hPair p hp (0,1)
  have hConn (a : EndCoordinates) :
      g.tensor q (CovariantSobolev.leviCivitaFormula g Y Y q) (X a q) = 0 := by
    have hs : (fun p => g.tensor p (Y p) (X a p)) =ᶠ[𝓝 q] fun _ => a.2 := by
      filter_upwards [hPairY a] with p hp
      exact (g.symmetric p _ _).trans hp
    have ha := ((hXS a q hqA).contMDiffAt (A.open_source.mem_nhds hqA)).mdifferentiableAt (by simp)
    rw [LeviCivitaKoszul.koszul g q Y Y (X a) hYDiff hYDiff ha,
      scalar_germ_mvfderiv q hs, scalar_germ_mvfderiv q (hPairY a),
      scalar_germ_mvfderiv q hPairYY, mvfderiv_const, mvfderiv_const,
      hBracket₁ a, hBracket₂ a, hBracketYY]
    simp
  have hZero : CovariantSobolev.leviCivitaFormula g Y Y q = 0 := by
    let b := CovariantSobolev.leviCivitaFormula g Y Y q
    let a := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A q b
    have hb : X a q = b := by
      rw [hXInv q hqA a]
      exact DFunLike.congr_fun (coordinate_inverse_differentials A hA hAi q hqA).2 b
    by_contra hn
    have h := hConn a
    change g.tensor q b (X a q) = 0 at h
    rw [hb] at h
    exact (ne_of_gt (g.positive q b hn)) h
  have hCz : z ∈ C.source := ⟨mem_chart_source _ _, mem_univ _⟩
  have hRead : A q = C z := congrArg C (hEread z hz)
  have hzA : C z ∈ A.target := hRead ▸ A.map_source hqA
  have hzq : A.symm (C z) = q := by rw [← hRead, A.left_inv hqA]
  have hc := ((hC z hCz).contMDiffAt (C.open_source.mem_nhds hCz)).continuousAt
  have hqCont := ((hAi (C z) hzA).contMDiffAt (A.open_target.mem_nhds hzA)).continuousAt.comp hc
  have hAt : ContinuousAt (A.symm ∘ C) z := hqCont
  have hNearZ : ∀ᶠ p in 𝓝 ((A.symm ∘ C) z), Y p = T p := by
    change ∀ᶠ p in 𝓝 (A.symm (C z)), Y p = T p
    rw [hzq]
    exact hGerm
  have hAlong : ∀ᶠ p in 𝓝 z, Y (A.symm (C p)) = T (A.symm (C p)) :=
    hAt.tendsto.eventually hNearZ
  refine ⟨Y,hY,?_,hZero⟩
  filter_upwards [C.open_source.mem_nhds hCz, hc.tendsto.eventually (A.open_target.mem_nhds hzA),
    hAlong] with p hpC hpT hYY
  have hDomain := hDom (C p) hpT
  rw [C.left_inv hpC] at hDomain
  let hp := hDomain.2
  have hP : A.symm (C p) = ASDGeometry.endPoint G e p hp := by
    change E.symm (C.symm (C p)) = _
    rw [C.left_inv hpC]
    exact hEinv p hp
  have hV := hXP (C p) hpT (0,1)
  rw [hLiftTime] at hV
  have hSub : (⟨C.symm (C p), (hDom (C p) hpT).2⟩ : {p : cyl // off e p}) = ⟨p,hp⟩ :=
    Subtype.ext (C.left_inv hpC)
  have hEnd := congrArg (fun z' : {p : cyl // off e p} =>
    (ASDGeometry.endVector G e z'.val z'.property (0,1) : Model 4)) hSub
  refine ⟨hp,?_⟩
  have hOut : (Y (A.symm (C p)) : Model 4) = ASDGeometry.endVector G e p hp (0,1) :=
    hYY.trans (hV.trans hEnd)
  exact hP ▸ hOut

run_cmd recordBoundary "PARALLEL_TIME_FIELD_CHECKED"

private def timeCurveAt (z : UnitS3 × Completion.PositiveTime) (s : ℝ) :
    UnitS3 × Completion.PositiveTime :=
  (z.1, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else z.2)

private theorem timeCurveAt_center (z : UnitS3 × Completion.PositiveTime) :
    timeCurveAt z z.2.val = z := by
  simp [timeCurveAt]

private theorem timeCurveAt_smooth_and_derivative (z : UnitS3 × Completion.PositiveTime)
    (s : ℝ) (hs : 0 < s) :
    ContMDiffAt 𝓘(ℝ,ℝ) Completion.ambientEndModel ∞ (timeCurveAt z) s ∧
    mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel (timeCurveAt z) s 1 = (0,1) := by
  let t (r : ℝ) := if h : 0 < r then (⟨r,h⟩ : Completion.PositiveTime) else z.2
  have hg : (Subtype.val ∘ t : ℝ → ℝ) =ᶠ[𝓝 s] id := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    change 0 < r at hr
    change (t r).val = r
    rw [show t r = ⟨r,hr⟩ from dite_eq_left hr]
  have ht : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ t s :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen t s).mp
      (contMDiffAt_id.congr_of_eventuallyEq hg)
  have htd := ht.mdifferentiableAt (by simp)
  have hv := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (t s)
  have hdt := hg.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp s hv.mdifferentiableAt htd, hv.mfderiv, mfderiv_id] at hdt
  have heq : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t s = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro r
    exact DFunLike.congr_fun hdt r
  have hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun _ : ℝ => z.1) s := contMDiffAt_const
  refine ⟨hc.prodMk ht, ?_⟩
  change mfderiv 𝓘(ℝ,ℝ) ((𝓡 3).prod 𝓘(ℝ,ℝ)) (fun r : ℝ => (z.1,t r)) s 1 = _
  rw [mfderiv_prodMk (hc.mdifferentiableAt (by simp)) htd, mfderiv_const, heq]
  rfl

private abbrev Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2

private def endColorProjection : (SU2Model →L[ℝ] SU2Model) →L[ℝ] Color :=
  AdjointModelIdentification.modelIdentification.val.toLinearIsometry.toContinuousLinearMap.comp
    originalModelAdjointCoefficientRetraction

/-- Differentiate the actual end color of a smooth native adjoint section along the real time germ. -/
private theorem actual_end_section_time_derivative {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    S.GeometryConditions → ∀ (e : Bool) (σ : ASDAdjoint.Section S.bundle),
      ASDAdjoint.SmoothSection S.bundle S.adjoint σ →
    ∀ (z : UnitS3 × Completion.PositiveTime) (s : ℝ) (_hs : 1 < s)
      (p : UnitS3 × Completion.PositiveTime), timeCurveAt z s = p →
      ∀ (hoff : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hoff;
    let v := ASDGeometry.endVector G e p hoff (0,1);
    let c := fun r => endColorProjection (originalActualAdjointEndSection S.bundle e σ (timeCurveAt z r));
    ContDiffAt ℝ ∞ c s ∧
    c s = AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficient S.bundle e q (σ q)) ∧
    HasDerivAt c (AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficient S.bundle e q (S.nativeAdjoint.val σ q v))) s := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom e σ hσ z s hs p hp hoff q v c
  subst p
  have hs₀ : 0 < s := lt_trans zero_lt_one hs
  obtain ⟨hcurve,hvel⟩ := timeCurveAt_smooth_and_derivative z s hs₀
  let p := timeCurveAt z s
  have htime : 1 < p.2.val := by
    change 1 < (if h : 0 < s then (⟨s,h⟩ : Completion.PositiveTime) else z.2).val
    rw [dite_eq_left hs₀]
    exact hs
  let W := originalActualAdjointEndSection S.bundle e σ
  have hW := original_actual_adjoint_endSection_smooth S.bundle S.adjoint e σ hσ p hoff
  have hComp : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,(SU2Model →L[ℝ] SU2Model)) ∞ (W ∘ timeCurveAt z) s :=
    hW.comp s hcurve
  have hd : HasDerivAt (W ∘ timeCurveAt z) (mvfderiv Completion.ambientEndModel W p (0,1)) s := by
    have hValues : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,(SU2Model →L[ℝ] SU2Model))
        (W ∘ timeCurveAt z) s) 1 = mvfderiv Completion.ambientEndModel W p (0,1) := by
      have h := DFunLike.congr_fun
        (mfderiv_comp s (hW.mdifferentiableAt (by simp)) (hcurve.mdifferentiableAt (by simp))) (1 : ℝ)
      change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,(SU2Model →L[ℝ] SU2Model)) (W ∘ timeCurveAt z) s) 1 =
        mvfderiv Completion.ambientEndModel W p
          (mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel (timeCurveAt z) s 1) at h
      rwa [hvel] at h
    rw [← hValues]
    exact (hComp.mdifferentiableAt (by simp)).hasMFDerivAt.hasFDerivAt.hasDerivAt
  have hzero (w : SU2Model) : originalActualBoundaryEndAction G S.boundary e p hoff (0,1) w = 0 := by
    have hSpatial : ASDGeometry.endSpatialVector G e p hoff (0,1) = 0 := by
      unfold ASDGeometry.endSpatialVector
      exact map_zero _
    ext i
    simp [originalActualBoundaryEndAction, hSpatial]
  have hCoeff : (originalActualEndomorphismCoefficient S.bundle e q (S.nativeAdjoint.val σ q v)).restrictScalars ℝ =
      mvfderiv Completion.ambientEndModel W p (0,1) := by
    apply ContinuousLinearMap.ext
    intro w
    have h := original_actual_native_adjoint_end_coefficient_formula S.bundle S.adjoint
      S.boundary S.reference hGeom.ends S.nativeAdjoint e σ hσ p htime hoff (0,1) w
    change ((originalActualEndomorphismCoefficient S.bundle e q (S.nativeAdjoint.val σ q v)).restrictScalars ℝ) w =
      (mvfderiv Completion.ambientEndModel W p (0,1)) w +
        originalActualBoundaryEndAction G S.boundary e p hoff (0,1) (W p w) -
        W p (originalActualBoundaryEndAction G S.boundary e p hoff (0,1) w) at h
    simpa only [hzero, map_zero, add_zero, sub_zero] using h
  refine ⟨endColorProjection.contDiff.contDiffAt.comp s (contMDiffAt_iff_contDiffAt.mp hComp), ?_, ?_⟩
  · change endColorProjection (W p) = _
    have hOff : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk) := hoff
    have hVal : W p =
        (originalActualEndomorphismCoefficient S.bundle e q (σ q)).restrictScalars ℝ := by
      unfold W originalActualAdjointEndSection
      rw [dite_eq_left hOff]
    rw [hVal]
    rfl
  · rw [← hCoeff] at hd
    exact endColorProjection.hasFDerivAt.comp_hasDerivAt s hd

run_cmd recordBoundary "ACTUAL_COLOR_FIRST_DERIVATIVE_CHECKED"
run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
theorem same_original_scalar_temporal_jets_are_the_exact_color_derivatives :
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
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
    (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
  ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
    ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
      let q := ASDGeometry.endPoint G e z hz;
      let v := ASDGeometry.endVector G e z hz (0,1);
      let timeCurve := fun (s : ℝ) =>
        (z.1, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else z.2);
      let coeff := fun (s : ℝ) => (idColor
        (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
          ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
            (fun y => T y 0) (timeCurve s)).restrictScalars ℝ)) : C);
      ContDiffAt ℝ ∞ coeff z.2.val ∧
      coeff z.2.val = read q (T q 0) ∧
      deriv coeff z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 1 q ![v]) ∧
      deriv (deriv coeff) z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v]) ∧
      read q ((φ q)⁻¹ • Δ (fun y : P => φ y • T y) q 0) =
        read q (Δ T q 0) - (2 * κ e) • deriv coeff z.2.val - (κ e)^2 • coeff z.2.val
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad cyl off φ κ Δ hGeom hWeight e U hU hRegion C idColor read T hT z hz ht
    q v timeCurve coeff
  let σ : ASDAdjoint.Section E := fun p => T p 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_section E J T hT
  obtain ⟨hSmooth,hVal,hFirst⟩ :=
    actual_end_section_time_derivative S hGeom e σ hσ z z.2.val ht z (timeCurveAt_center z) hz
  change ContDiffAt ℝ ∞ coeff z.2.val at hSmooth
  change coeff z.2.val = read q (T q 0) at hVal
  change HasDerivAt coeff (read q (Dref.val σ q v)) z.2.val at hFirst
  have hJet : CovariantSobolev.jetAt ad g Dref.val T 1 q ![v] = Dref.val σ q v :=
    actual_scalar_first_jet_is_native_derivative E J g Aref Dref T q ![v]
  have hd₁ : deriv coeff z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 1 q ![v]) := by
    rw [hJet]
    exact hFirst.deriv
  obtain ⟨X,hX,hXNear,hParallel⟩ := actual_end_time_field S hGeom e U hU hRegion z hz ht
  have hXq : X q = v := by
    obtain ⟨_,h⟩ := hXNear.self_of_nhds
    exact h
  let R : ASDAdjoint.Section E := fun p => Dref.val σ p (X p)
  have hR : ASDAdjoint.SmoothSection E J R :=
    original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
      E J Aref Dref σ hσ X hX
  let cR : ℝ → C := fun s =>
    endColorProjection (originalActualAdjointEndSection E e R (timeCurveAt z s))
  have hCurve := (timeCurveAt_smooth_and_derivative z z.2.val (lt_trans zero_lt_one ht)).1
  have hNear : ∀ᶠ s in 𝓝 z.2.val, ∃ hs : off e (timeCurveAt z s),
      X (ASDGeometry.endPoint G e (timeCurveAt z s) hs) =
        ASDGeometry.endVector G e (timeCurveAt z s) hs (0,1) := by
    have hCenter : Tendsto (timeCurveAt z) (𝓝 z.2.val) (𝓝 z) := by
      simpa only [timeCurveAt_center] using hCurve.continuousAt.tendsto
    exact hCenter.eventually hXNear
  have hDerivativeGerm : deriv coeff =ᶠ[𝓝 z.2.val] cR := by
    filter_upwards [Ioi_mem_nhds ht,hNear] with s hs hXs
    obtain ⟨hoff,hXs⟩ := hXs
    let p := timeCurveAt z s
    let q' := ASDGeometry.endPoint G e p hoff
    let v' := ASDGeometry.endVector G e p hoff (0,1)
    obtain ⟨_,_,hσs⟩ :=
      actual_end_section_time_derivative S hGeom e σ hσ z s hs p rfl hoff
    obtain ⟨_,hRs,_⟩ :=
      actual_end_section_time_derivative S hGeom e R hR z s hs p rfl hoff
    have hValue : cR s = read q' (R q') := hRs
    have hTime : deriv coeff s = read q' (Dref.val σ q' v') := hσs.deriv
    change X q' = v' at hXs
    rw [hTime,hValue,← hXs]
  obtain ⟨_,_,hRFirst⟩ :=
    actual_end_section_time_derivative S hGeom e R hR z z.2.val ht z (timeCurveAt_center z) hz
  have hJ₂ : CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v] = Dref.val R q v := by
    have h := original_adjoint_scalar_second_jet_native_value E J g Aref Dref T hT X X hX hX q
    rw [hParallel, map_zero, sub_zero, hXq] at h
    exact h
  have hd₂ : deriv (deriv coeff) z.2.val =
      read q (CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v]) := by
    rw [hDerivativeGerm.deriv_eq, hJ₂]
    exact hRFirst.deriv
  refine ⟨hSmooth,hVal,hd₁,hd₂,?_⟩
  have hW := (OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly.same_two_ends_have_their_exact_literal_signed_weight_shift
      S hGeom hWeight e U hU hRegion T hT z hz ht).2
  let L : ASDAdjoint.Fiber E q →L[ℝ] C :=
    idColor.toLinearIsometry.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear E e q)
  have hL (a : ASDAdjoint.Fiber E q) : L a = read q a :=
    congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e q a)
  rw [← hL, hW]
  simp only [map_sub, map_smul]
  simp only [hL]
  rw [hd₁,hVal]
run_cmd recordBoundary "EXACT_ORIGINAL_COLOR_TIME_JETS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
