import P043SourceInversePrefixAssembly02


/-! Original helper P043OriginalCanonicalPhysicalRead; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! The actual canonical original SOURCE field, read in any normalized
regular chart through an actual arrow into an ordinary retained chart.
The original core supplies the field; the full coefficient family and
the true manifold derivative supply its physical reading. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCanonicalPhysicalRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapDivisor001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG06.Rescue809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections P026FullBundle P026FullFamilyGroupoid
open P026Ordinary P026FullOriginalRead
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalSource.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043RotationOriginalSource
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1) (s : OriginalCore S 1 R1)
local notation "source" => P043RotationOriginalSource.sourceSection x d n S hn anchor w hS hAb pos hR R1 s
variable {i : Normalized809Index x d n S}
  (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (A : Arrow x d n S hn w.Q.D7.charts.beta i (.inr (.inr (.inr ⟨q,a⟩))))
  (z : E4) (hz : z∈A.base.source)

include q a A hz in
p043_inverse_observe "canonical_one_physical_local_private"
private def p043CanonicalOnePhysicalLocalProof (P : E4→Complement S.completion)
    (U : Set E4) (hU : IsOpen U) (hzU : z∈U)
    (hP : ∀y∈U,OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y) (P y)) (v : E4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have he : ((ordinaryPoint x d S q a) ∘ A.base)=ᶠ[𝓝 z] P := by
    filter_upwards [A.base.open_source.mem_nhds hz,hU.mem_nhds hzU] with y hy hyU
    exact originalLift_unique x d n S
      (arrow_original_lift x d n S anchor hn w q a A y hy) (hP y hyU)
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
  have hp : ordinaryPoint x d S q a (A.base z)=P z := he.eq_of_nhds
  have hc := canonical_one_physical_comp x d n S hS hAb anchor hn w pos hR R1 s q a A z hz v
  have hdRead := congrArg
    (fun L : E4 →L[ℝ] E4 =>
      physicalTensor S R1 s (ordinaryPoint x d S q a (A.base z)) (fun _ => L v)) hd
  have hAtOriginal := hc.trans hdRead
  have hPoint := congrArg
    (fun p : Complement S.completion =>
      actualPhysicalFibreRead x d n S hn anchor hS hAb hR i z p
        (canonicalOne source i z v) =
      physicalTensor S R1 s p (fun _ => mfderiv (𝓡 4) (𝓡 4) P z v)) hp
  exact Eq.mp hPoint hAtOriginal

p043_inverse_observe "canonical_one_physical_local"
theorem canonical_one_physical_local :
    p043_inverse_whole_constant_type% (@p043CanonicalOnePhysicalLocalProof.{u}) :=
  @p043CanonicalOnePhysicalLocalProof.{u}

p043_inverse_observe "canonical_one_physical_local_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CanonicalOnePhysicalLocalProof
  let publicInfo ← Lean.getConstInfo ``canonical_one_physical_local
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original local physical read must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Local physical alias changed the complete original proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Local physical alias is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "R1", "s", "i", "q", "a", "A", "z", "hz", "P", "U", "hU", "hzU", "hP", "v"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Local physical read changed its complete original26-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 3 then Lean.BinderInfo.instImplicit
      else if index == 14 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Local physical read changed original argument explicitness"
    if index != 3 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Local physical read changed original argument name or order"
  pure ()

p043_inverse_observe "canonical_one_physical_local_literal_original_type"
#check (fun (P : E4→Complement S.completion) (U : Set E4) (hU : IsOpen U) (hzU : z∈U)
    (hP : ∀y∈U,OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y) (P y)) =>
  (canonical_one_physical_local x d n S hS hAb anchor hn w pos hR R1 s q a A z hz
    P U hU hzU hP : ∀ (v : E4),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR i z (P z)
      (canonicalOne source i z v)=
      physicalTensor S R1 s (P z) (fun _=>mfderiv (𝓡 4) (𝓡 4) P z v)))



/- An actual physical lift inside the original retained region supplies
its ordinary arrow by the unchanged original normalized atlas. -/
p043_inverse_observe "canonical_one_physical_of_lift_private"
private def p043CanonicalOnePhysicalOfLiftProof (P : E4→Complement S.completion)
    (U : Set E4) (hU : IsOpen U) (hzU : z∈U)
    (hzD : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hP : ∀y∈U,OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y) (P y))
    (hpiece : (P z).val∈capAttachmentOriginalPiece x d S.completion)
    (hbeta : (P z).val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta))
    (v : E4) := show (_ : Prop) from by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  obtain ⟨q,a,y,hy,hpoint⟩ := P043OrdinaryPhysicalCoverage.regular_coverage
    x d n S w.Q.D7.charts.beta (P z) hpiece hbeta
  obtain ⟨p0,hp0,hproj0⟩ := hP z hzU
  obtain ⟨p1,hp1,hproj1⟩ := P043OrdinaryPhysicalCoverage.point_projection
    x d n S w.Q.D7.charts.beta q a y hy
  have hp : p0=p1 := Subtype.ext (hp0.trans (hp1.trans (congrArg Subtype.val hpoint)).symm)
  have hproj : (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z=
      (retained809OrdinaryNormalizedChart x d n S w.Q.D7.charts.beta q a).projection y := by
    exact hproj0.symm.trans
      ((congrArg
        (KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing.rightInclusion
          (actualTwoCapOverlap x d S.completion)) hp).trans hproj1.symm)
  obtain ⟨G,hG,_⟩ := normalized_native_lift w.Q.D7.charts w.Q.g w.Q.D5
    i (.inr (.inr (.inr ⟨q,a⟩))) z y hzD hy hproj
  exact canonical_one_physical_local x d n S hS hAb anchor hn w pos hR R1 s q a G z hG
    P U hU hzU hP v

p043_inverse_observe "canonical_one_physical_of_lift"
theorem canonical_one_physical_of_lift :
    p043_inverse_whole_constant_type% (@p043CanonicalOnePhysicalOfLiftProof.{u}) :=
  @p043CanonicalOnePhysicalOfLiftProof.{u}

p043_inverse_observe "canonical_one_physical_of_lift_whole_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CanonicalOnePhysicalOfLiftProof
  let publicInfo ← Lean.getConstInfo ``canonical_one_physical_of_lift
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original physical lift must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Physical lift alias changed its complete original proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Physical lift alias is not the unapplied original proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "R1", "s", "i", "z", "P", "U", "hU", "hzU", "hzD", "hP", "hpiece", "hbeta", "v"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Physical lift changed the complete original25-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 3 then Lean.BinderInfo.instImplicit
      else if index == 14 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Physical lift changed original argument explicitness"
    if index != 3 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Physical lift changed original argument name or order"
  pure ()

p043_inverse_observe "canonical_one_physical_of_lift_literal_original_type"
#check (fun (P : E4→Complement S.completion)
    (U : Set E4) (hU : IsOpen U) (hzU : z∈U)
    (hzD : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
    (hP : ∀y∈U,OriginalLift x d n S
      ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y) (P y))
    (hpiece : (P z).val∈capAttachmentOriginalPiece x d S.completion)
    (hbeta : (P z).val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta)) =>
  (canonical_one_physical_of_lift x d n S hS hAb anchor hn w pos hR R1 s
    (i:=i) z P U hU hzU hzD hP hpiece hbeta : ∀ (v : E4),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR i z (P z)
      (canonicalOne source i z v)=
      physicalTensor S R1 s (P z) (fun _=>mfderiv (𝓡 4) (𝓡 4) P z v)))
#print axioms p043CanonicalOnePhysicalOfLiftProof

#print axioms canonical_one_physical_of_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCanonicalPhysicalRead

end
end SourceAssemblyPart12
