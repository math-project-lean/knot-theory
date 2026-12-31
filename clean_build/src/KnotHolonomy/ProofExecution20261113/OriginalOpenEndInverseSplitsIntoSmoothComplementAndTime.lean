import KnotHolonomy.ProofExecution20261113.OriginalOpenEndsHaveGlobalSmoothInverseCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalOpenEndInverseSplitsIntoSmoothComplementAndTime

variable {K : Representative} {d : ImmersedDisk K}

private abbrev endRegion (G : Completion.Geometry d) (e : Bool) :
    Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ range (openEndMap (d := d) e)}

private theorem inRegion (G : Completion.Geometry d) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)) :
    endPoint G e p hp ∈ endRegion G e :=
  ⟨p, rfl⟩

-- On the actual complement, restrict the inverse of the ambient end
-- diffeomorphism. Its differential undoes the full complement vector:
-- the intermediate tangent vector is the derivative in the ambient space.
set_option maxHeartbeats 900000 in
private theorem inverseOnComplement (d : ImmersedDisk K) (e : Bool) :
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    let V := endRegion G e
    IsOpen V ∧
    ∃ Y : ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime,
      ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ Y V ∧
      (∀ q ∈ V, E (Y q) = q.val) ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : E p ∉ range (Completion.surfaceMap d)),
        Y (endPoint G e p hp) = p ∧ Bijective (endVector G e p hp) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          (mfderiv (𝓡 4) Completion.ambientEndModel Y (endPoint G e p hp)
            (endVector G e p hp v) : Model 3 × ℝ) = v := by
  intro G E V
  let := G.ambientCharts
  let := G.ambientManifold
  obtain ⟨D, _, _, ht, _, hleft, hright, hdiff⟩ :=
    OriginalOpenEndsHaveGlobalSmoothInverseCoordinates.openEndCoordinates d e
  let ι := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  have hi : ContMDiff (𝓡 4) (𝓡 4) ∞ ι :=
    contMDiff_subtype_val (U := G.complementOpen)
  have ho : IsOpen (range E) := by
    rw [← ht]
    exact D.open_target
  have hs : ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ D.symm (range E) := by
    rw [← ht]
    exact D.symm.contMDiffOn
  have hm : MapsTo ι V (range E) := fun _ h => h
  refine ⟨ho.preimage hi.continuous, D.symm ∘ ι, hs.comp hi.contMDiffOn hm,
    fun q hq => hright (ι q) (hm hq), ?_⟩
  intro p hp
  obtain ⟨_, hinv, _, hv⟩ := hdiff p
  obtain ⟨hb, hpush⟩ := hv hp
  refine ⟨hleft p, hb, ?_⟩
  intro v
  let q := endPoint G e p hp
  have hq : ι q ∈ range E := ⟨p, rfl⟩
  have hd := ((hs (ι q) hq).contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt (𝓡 4) (𝓡 4) ι q :=
    hi.mdifferentiableAt (by simp)
  have hc := DFunLike.congr_fun (mfderiv_comp q hd hj) (endVector G e p hp v)
  have hmove := congrArg (mfderiv (𝓡 4) Completion.ambientEndModel D.symm (E p))
    (hpush v)
  exact hc.trans (hmove.trans (hinv v))

-- For both the open knot complement and the positive time interval
-- the induced charts make the inclusion differential the model identity.
set_option maxHeartbeats 900000 in
private theorem inclusionDerivative {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ F H) [I.Boundaryless] (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ F := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (Subtype.val : U → M)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x.val ((extChartAt I x).symm v).val = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

-- Construct a single lift on the entire open image. The chosen complement
-- point only gives a value at points where the inverse has no such lift.
set_option maxHeartbeats 900000 in
private theorem splitCoordinates (G : Completion.Geometry d) (e : Bool)
    (Y : ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime)
    (hY : ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ Y (endRegion G e))
    (hr : ∀ q ∈ endRegion G e, openEndMap (d := d) e (Y q) = q.val) :
    let k := endKnot (K := K) e
    ∃ (f : ASDGeometry.Complement G → KnotHolonomy.Family.KnotComplement.Complement k)
      (u : ASDGeometry.Complement G → ℝ),
      ContMDiffOn (𝓡 4) (𝓡 3) ∞ f (endRegion G e) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u (endRegion G e) ∧
      (∀ q ∈ endRegion G e, (f q).val = (Y q).1) ∧
      u = Subtype.val ∘ Prod.snd ∘ Y := by
  classical
  intro k
  let E := openEndMap (d := d) e
  let f (q : ASDGeometry.Complement G) : KnotHolonomy.Family.KnotComplement.Complement k :=
    if h : E (Y q) ∉ range (Completion.surfaceMap d) then
      endBoundaryPoint G e (Y q) h
    else KnotHolonomy.Family.KnotComplement.chosenPoint k
  have hval (q) (hq : q ∈ endRegion G e) : (f q).val = (Y q).1 := by
    have h : E (Y q) ∉ range (Completion.surfaceMap d) := by
      unfold E
      rw [hr q hq]
      exact q.property
    unfold f
    rw [dite_eq_left h]
    rfl
  have hf : ContMDiffOn (𝓡 4) (𝓡 3) ∞ f (endRegion G e) := by
    intro q hq
    apply (ContMDiffWithinAt.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen k) f (endRegion G e) q).mp
    exact (hY q hq).fst.congr hval (hval q hq)
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (Prod.snd ∘ Y) (endRegion G e) :=
    fun q hq => (hY q hq).snd
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : Completion.PositiveTime → ℝ) :=
    contMDiff_subtype_val (U := Completion.positiveTimeOpen)
  exact ⟨f, Subtype.val ∘ Prod.snd ∘ Y, hf, ht.comp_contMDiffOn hs, hval, rfl⟩

-- Differentiate the equality of the two maps to the sphere on a
-- neighborhood, before projecting a tangent to the product to its first slot.
set_option maxHeartbeats 900000 in
private theorem spatialDerivative (G : Completion.Geometry d) (k : Representative)
    (Y : ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime)
    (f : ASDGeometry.Complement G → KnotHolonomy.Family.KnotComplement.Complement k)
    (q : ASDGeometry.Complement G)
    (hY : MDifferentiableAt (𝓡 4) Completion.ambientEndModel Y q)
    (hf : MDifferentiableAt (𝓡 4) (𝓡 3) f q)
    (he : Subtype.val ∘ f =ᶠ[𝓝 q] Prod.fst ∘ Y)
    (w : TangentSpace (𝓡 4) q) :
    (mfderiv (𝓡 4) (𝓡 3) f q w : Model 3) =
      (mfderiv (𝓡 4) Completion.ambientEndModel Y q w).1 := by
  let U := KnotHolonomy.Family.KnotComplement.complementOpen k
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → UnitS3) (f q) :=
    (contMDiff_subtype_val (U := U) (I := 𝓡 3) (n := ∞) (f q)).mdifferentiableAt
      (by simp)
  have hl := mfderiv_comp q hi hf
  have hr := mfderiv_comp q
    (mdifferentiableAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) hY
  rw [inclusionDerivative, he.mfderiv_eq] at hl
  rw [mfderiv_fst] at hr
  exact (DFunLike.congr_fun hl w).symm.trans (DFunLike.congr_fun hr w)

set_option maxHeartbeats 900000 in
private theorem timeDerivative (G : Completion.Geometry d)
    (Y : ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime)
    (q : ASDGeometry.Complement G)
    (hY : MDifferentiableAt (𝓡 4) Completion.ambientEndModel Y q)
    (w : TangentSpace (𝓡 4) q) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (Subtype.val ∘ Prod.snd ∘ Y) q w : ℝ) =
      (mfderiv (𝓡 4) Completion.ambientEndModel Y q w).2 := by
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) (Prod.snd (Y q)) :=
    (contMDiff_subtype_val (U := Completion.positiveTimeOpen)
      (I := 𝓘(ℝ, ℝ)) (n := ∞) (Y q).2).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, ℝ)
      (Prod.snd : UnitS3 × Completion.PositiveTime → Completion.PositiveTime) (Y q) :=
    mdifferentiableAt_snd
  have hl := mfderiv_comp q hi (hπ.comp q hY)
  have hr := mfderiv_comp q hπ hY
  rw [inclusionDerivative] at hl
  rw [mfderiv_snd] at hr
  exact (DFunLike.congr_fun hl w).trans (DFunLike.congr_fun hr w)

-- This identity records the inverse derivative in the definition of
-- endSpatialVector, so that nonsingularity refers to the prescribed vectors.
set_option maxHeartbeats 900000 in
private theorem spatialVectorValue (G : Completion.Geometry d) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    (endSpatialVector G e p hp v : Model 3) = v.1 := by
  unfold endSpatialVector
  rw [inclusionDerivative]
  exact congrArg (fun L : Model 3 →L[ℝ] Model 3 => L v.1)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 3))

set_option maxHeartbeats 900000 in
theorem openEndComplementCoordinates :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    let P := ASDGeometry.Complement G
    let V : Set P := {q | q.val ∈ range E}
    IsOpen V ∧
    ∃ (f : P → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) e))
      (u : P → ℝ),
      ContMDiffOn (𝓡 4) (𝓡 3) ∞ f V ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u V ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : E p ∉ range (Completion.surfaceMap d)),
        f (endPoint G e p hp) = endBoundaryPoint G e p hp ∧
        u (endPoint G e p hp) = p.2.val ∧
        Bijective (endVector G e p hp) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          (mfderiv (𝓡 4) (𝓡 3) f (endPoint G e p hp)
            (endVector G e p hp v) : Model 3) = endSpatialVector G e p hp v ∧
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u (endPoint G e p hp)
            (endVector G e p hp v) : ℝ) = v.2 ∧
          (endSpatialVector G e p hp v = 0 → v.2 = 0 → v = 0) := by
  intro K d e G E P V
  obtain ⟨ho, Y, hY, hr, he⟩ := inverseOnComplement d e
  obtain ⟨f, u, hf, hu, hval, huval⟩ := splitCoordinates G e Y hY hr
  refine ⟨ho, f, u, hf, hu, ?_⟩
  intro p hp
  let k := endKnot (K := K) e
  let q := endPoint G e p hp
  have hq : q ∈ V := inRegion G e p hp
  obtain ⟨hy, hb, hvel⟩ := he p hp
  have hspace : f q = endBoundaryPoint G e p hp := by
    apply Subtype.ext
    exact (hval q hq).trans (congrArg Prod.fst hy)
  have htime : u q = p.2.val := by
    rw [huval]
    exact congrArg (fun z : UnitS3 × Completion.PositiveTime => z.2.val) hy
  have hlocal : Subtype.val ∘ f =ᶠ[𝓝 q] Prod.fst ∘ Y := by
    filter_upwards [ho.mem_nhds hq] with a ha
    exact hval a ha
  have hdy := ((hY q hq).contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdf := ((hf q hq).contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  refine ⟨hspace, htime, hb, ?_⟩
  intro v
  have hfirst := spatialVectorValue G e p hp v
  refine ⟨?_, ?_, ?_⟩
  · have hd := spatialDerivative G k Y f q hdy hdf hlocal (endVector G e p hp v)
    exact hd.trans ((congrArg Prod.fst (hvel v)).trans hfirst.symm)
  · rw [huval]
    have hd := timeDerivative G Y q hdy (endVector G e p hp v)
    exact hd.trans (congrArg Prod.snd (hvel v))
  · intro h₁ h₂
    exact Prod.ext (hfirst.symm.trans h₁) h₂

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool),
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    let P := ASDGeometry.Complement G
    let V : Set P := {q | q.val ∈ range E}
    IsOpen V ∧
    ∃ (f : P → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) e))
      (u : P → ℝ),
      ContMDiffOn (𝓡 4) (𝓡 3) ∞ f V ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u V ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : E p ∉ range (Completion.surfaceMap d)),
        f (endPoint G e p hp) = endBoundaryPoint G e p hp ∧
        u (endPoint G e p hp) = p.2.val ∧
        Bijective (endVector G e p hp) ∧
        ∀ v : TangentSpace Completion.ambientEndModel p,
          (mfderiv (𝓡 4) (𝓡 3) f (endPoint G e p hp)
            (endVector G e p hp v) : Model 3) = endSpatialVector G e p hp v ∧
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u (endPoint G e p hp)
            (endVector G e p hp v) : ℝ) = v.2 ∧
          (endSpatialVector G e p hp v = 0 → v.2 = 0 → v = 0) := openEndComplementCoordinates

end KnotHolonomy.ProofExecution20261113.OriginalOpenEndInverseSplitsIntoSmoothComplementAndTime
