import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheOrdinaryEndChartRecoversTheActualCylinderCoordinates
open OriginalTheOrdinaryEndChartTransportsTheActualSignedFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndCoordinatesResolveEveryPhysicalTangent

universe u

private abbrev Four := Model 4
private abbrev Three := Model 3

/-- The cylinder has the order space, time. The inverse coordinates
have the order time, space. No orientation convention enters here. -/
private theorem split_bijective
    (V : Three → ℝ → Four) (J : Four →L[ℝ] ℝ × Three)
    (D : Three →L[ℝ] Three) (hD : Bijective D)
    (hr : ∀ v s, J (V v s) = (s,D v)) :
    Bijective J ∧ Bijective (fun x : Three × ℝ => V x.1 x.2) := by
  have hs : Surjective J := by
    rintro ⟨s,x⟩
    obtain ⟨v,rfl⟩ := hD.2 x
    exact ⟨V v s,hr v s⟩
  have hdim : Module.finrank ℝ Four = Module.finrank ℝ (ℝ × Three) := by
    simp [Four, Three, Model, Module.finrank_prod]
  have hi : Injective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim (f := J.toLinearMap)).mpr hs
  refine ⟨⟨hi,hs⟩,?_,?_⟩
  · rintro ⟨v,s⟩ ⟨u,r⟩ h
    have he : (s,D v) = (r,D u) :=
      (hr v s).symm.trans ((congrArg J h).trans (hr u r))
    exact Prod.ext (hD.1 (congrArg Prod.snd he)) (congrArg Prod.fst he)
  · intro X
    obtain ⟨v,hv⟩ := hD.2 (J X).2
    refine ⟨(v,(J X).1),hi ?_⟩
    change J (V v (J X).1) = J X
    rw [hr,hv]

private theorem space_bijective
    {K : Representative} (e : Bool) (x p : EndBase K e)
    (hp : p ∈ (chartAt (Model 3) x).source) :
    let χ := extChartAt (𝓡 3) x
    Bijective (mfderiv (𝓡 3) (𝓡 3) χ p) := by
  intro χ
  have hs : p ∈ χ.source := by
    unfold χ
    rw [extChartAt_source]
    exact hp
  let D : Three →L[ℝ] Three := mfderiv (𝓡 3) (𝓡 3) χ p
  let R : Three →L[ℝ] Three :=
    mfderivWithin (𝓡 3) (𝓡 3) χ.symm (Set.range (⇑(𝓡 3))) (χ p)
  have hleft : LeftInverse R D := by
    intro v
    exact DFunLike.congr_fun
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (x := x) hs) v
  have hright : RightInverse R D := by
    intro v
    exact DFunLike.congr_fun
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓡 3) (x := x) hs) v
  exact ⟨hleft.injective,hright.surjective⟩

/-- For the product map itself, recenter at the very cylinder point
being tested. The derivative of the inverse coordinates composed with
the forward chart gives a linear map from physical vectors to pairs. -/
private theorem physical_bijective
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (w : NativeEndCylinder K e) (J : Model 4 → ℝ × Model 3),
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let a₀ : D := (w.1, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let q := (c w).val
    let C := chartAt (Model 4) q
    let z := C q
    let χ := extChartAt (𝓡 3) w.1
    (∀ (v : TangentSpace (𝓡 3) w.1) (s : ℝ),
      fderiv ℝ J z (mfderiv (𝓡 4) (𝓡 4) C q (V a₀ v s)) =
        (s, mfderiv (𝓡 3) (𝓡 3) χ w.1 v)) →
    Bijective (fun x : Model 3 × ℝ => V a₀ x.1 x.2) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro w J D j E a₀ V q C z χ hcenter
  let D₃ : Three →L[ℝ] Three := mfderiv (𝓡 3) (𝓡 3) χ w.1
  let D₄ : Four →L[ℝ] Four := mfderiv (𝓡 4) (𝓡 4) C q
  let W := (fderiv ℝ J z).comp D₄
  have hD : Bijective D₃ := space_bijective e w.1 w.1 (mem_chart_source (Model 3) w.1)
  have hr (v : Three) (s : ℝ) : W (V a₀ v s) = (s,D₃ v) := hcenter v s
  exact (split_bijective (V a₀) W D₃ hD hr).2

/-- The inverse in the definition of the native pullback uses the
range of the model, even away from the centre of the chart. -/
private theorem native_inverse {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : P) (y : Model 4),
      let C := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      y ∈ C.target →
      ∀ X : TangentSpace (𝓡 4) (C.symm y),
        mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
          (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) X) = X := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q y C t hy X
  have ht : y ∈ t.target := by
    unfold t
    rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
    exact hy
  exact DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 4) (x := q) ht) X

private theorem read_pair
    (U : Four →L[ℝ] Four) (β : Four [⋀^Fin 2]→L[ℝ] ℝ)
    (X Y v u : Four) (hv : U X = v) (hu : U Y = u) :
    (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap U ![X,Y] =
      (β ![v,u] : ℂ) := by
  have h : U ∘ ![X,Y] = ![v,u] := by
    funext i
    fin_cases i
    · exact hv
    · exact hu
  change (β (U ∘ ![X,Y]) : ℂ) = _
  rw [h]

/-- A test on cylinder pairs is equivalent to equality of the two
alternating maps. Both directions retain the original inverse derivative. -/
private theorem test_pullback
    (V d : Three → ℝ → Four) (U : Four →L[ℝ] Four)
    (hs : Surjective (fun x : Three × ℝ => d x.1 x.2))
    (hi : ∀ v s, U (d v s) = V v s)
    (β : Four [⋀^Fin 2]→L[ℝ] ℝ) (F : Four [⋀^Fin 2]→L[ℝ] ℂ) :
    (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap U = F ↔
      ∀ v u s r, (β ![V v s,V u r] : ℂ) = F ![d v s,d u r] := by
  let A := (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap U
  have hpair (v u : Three) (s r : ℝ) :
      A ![d v s,d u r] = (β ![V v s,V u r] : ℂ) :=
    read_pair U β _ _ _ _ (hi v s) (hi u r)
  constructor
  · intro h v u s r
    exact (hpair v u s r).symm.trans (DFunLike.congr_fun h _)
  · intro h
    apply ContinuousAlternatingMap.ext
    intro X
    obtain ⟨⟨v,s⟩,hv⟩ := hs (X 0)
    obtain ⟨⟨u,r⟩,hu⟩ := hs (X 1)
    have he : X = ![d v s,d u r] := by
      funext i
      fin_cases i
      · exact hv.symm
      · exact hu.symm
    rw [he]
    exact (hpair v u s r).trans (h v u s r)

/-- Spatial recovery is computed at the measured spatial coordinate
and not at the centre. This identifies the inverse pair without a
choice of preimage from the finite dimensional argument. -/
private theorem recover_space
    {K : Representative} (e : Bool) (x p : EndBase K e)
    (hp : p ∈ (chartAt (Model 3) x).source) :
    let χ := extChartAt (𝓡 3) x
    let R : Three →L[ℝ] Three :=
      mfderivWithin (𝓡 3) (𝓡 3) χ.symm χ.target (χ p)
    ∀ v : TangentSpace (𝓡 3) p, R (mfderiv (𝓡 3) (𝓡 3) χ p v) = v := by
  intro χ R v
  have hs : p ∈ χ.source := by
    unfold χ
    rw [extChartAt_source]
    exact hp
  have ht : χ p ∈ χ.target := χ.map_source hs
  have ho : IsOpen χ.target := isOpen_extChartAt_target (I := 𝓡 3) x
  have hi := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (x := x) hs) v
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hi
  unfold R
  rw [mfderivWithin_of_isOpen ho ht]
  exact hi

private theorem recover_velocity
    (V d : Three → ℝ → Four) (U : Four →L[ℝ] Four)
    (J : Four →L[ℝ] ℝ × Three) (D R : Three →L[ℝ] Three)
    (hs : Surjective (fun x : Three × ℝ => d x.1 x.2))
    (hi : ∀ v s, U (d v s) = V v s)
    (hr : ∀ v s, J (d v s) = (s,D v))
    (hR : ∀ v, R (D v) = v) :
    ∀ X : Four,
      d (R (J X).2) (J X).1 = X ∧ U X = V (R (J X).2) (J X).1 := by
  intro X
  obtain ⟨⟨v,s⟩,hv⟩ := hs X
  have hd : d v s = X := hv
  have hτ : (J X).1 = s := by
    rw [← hd,hr]
  have hsp : R (J X).2 = v := by
    rw [← hd,hr]
    exact hR v
  rw [hτ,hsp]
  exact ⟨hd,(congrArg U hd.symm).trans (hi v s)⟩

theorem signed_end_coordinates_resolve_every_physical_tangent :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let χ := extChartAt (𝓡 3) w.1
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let t := extChartAt (𝓡 4) q
    let U := fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    (∀ a : D, 1 < a.2.val →
      Bijective (fun x : Model 3 × ℝ => V a x.1 x.2)) ∧
    ∀ (J : Model 4 → ℝ × Model 3) (y : Model 4), y ∈ C.target →
    ∀ a : D, 1 < a.2.val → a.1 ∈ (chartAt (Model 3) w.1).source →
      let d := fun (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
        (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V a v s) : Model 4)
      (∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
        fderiv ℝ J y (d v s) = (s, mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) →
      Bijective (fderiv ℝ J y) ∧
      Bijective (fun x : Model 3 × ℝ => d x.1 x.2) ∧
      (∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ), U y (d v s) = V a v s) ∧
      (∀ X : TangentSpace (𝓡 4) (C.symm y),
        ∃ v : TangentSpace (𝓡 3) a.1, ∃ s : ℝ, V a v s = X ∧
          fderiv ℝ J y (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) X) =
            (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) ∧
      (∀ X : Model 4, ∃ v : TangentSpace (𝓡 3) a.1, ∃ s : ℝ,
        d v s = X ∧ U y X = V a v s ∧
        fderiv ℝ J y X = (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) ∧
      (let R : Model 3 →L[ℝ] Model 3 :=
         mfderivWithin (𝓡 3) (𝓡 3) χ.symm χ.target (χ a.1)
       ∀ X : Model 4,
         let v := R (fderiv ℝ J y X).2
         let s := (fderiv ℝ J y X).1
         d v s = X ∧ U y X = V a v s) ∧
      ∀ (β : TangentSpace (𝓡 4) (C.symm y) [⋀^Fin 2]→L[ℝ] ℝ)
        (F : Model 4 [⋀^Fin 2]→L[ℝ] ℂ),
        (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap (U y) = F ↔
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
            (β ![V a v s,V a u r] : ℂ) = F ![d v s,d u r] := by
  intro K disk ν omega S hG e c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w D j E q C χ V t U
  have hV (a : D) (ha : 1 < a.2.val) :
      Bijective (fun x : Model 3 × ℝ => V a x.1 x.2) := by
    let p : NativeEndCylinder K e := (a.1,⟨a.2.val,ha⟩)
    obtain ⟨_,J,_,_,_,_,_,_,_,_,_,_,_,_,hcenter,_⟩ :=
      ordinary_end_chart_transports_the_actual_signed_frame S hG e c frame hframe p
    exact physical_bijective G e c p J hcenter
  refine ⟨hV,?_⟩
  intro J y hy a ha hx d hread
  let D₃ : Three →L[ℝ] Three := mfderiv (𝓡 3) (𝓡 3) χ a.1
  have hD : Bijective D₃ := space_bijective e w.1 a.1 hx
  obtain ⟨hJ,hd⟩ := split_bijective d (fderiv ℝ J y) D₃ hD hread
  have hi (v : TangentSpace (𝓡 3) a.1) (s : ℝ) :
      U y (d v s) = V a v s :=
    native_inverse G q y hy (V a v s)
  refine ⟨hJ,hd,hi,?_,?_,?_,?_⟩
  · intro X
    obtain ⟨⟨v,s⟩,hv⟩ := (hV a ha).2 X
    have hv' : V a v s = X := hv
    refine ⟨v,s,hv',?_⟩
    let F : Model 4 → Model 4 := mfderiv (𝓡 4) (𝓡 4) C (C.symm y)
    exact (congrArg (fun X => fderiv ℝ J y (F X)) hv'.symm).trans (hread v s)
  · intro X
    obtain ⟨⟨v,s⟩,hv⟩ := hd.2 X
    have hd' : d v s = X := hv
    refine ⟨v,s,hd',?_,?_⟩
    · rw [← hd']
      exact hi v s
    · rw [← hd']
      exact hread v s
  · intro R
    exact recover_velocity (V a) d (U y) (fderiv ℝ J y) D₃ R hd.2 hi hread
      (recover_space e w.1 a.1 hx)
  · intro β F
    exact test_pullback (V a) d (U y) hd.2 hi β F

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ frame : ∀ q : nativeEndRegion G e, Fin 4 → TangentSpace (𝓡 4) q.val,
    SameSignedEndFrame S e c frame →
    ∀ w : NativeEndCylinder K e,
    let D := EndBase K e × Completion.PositiveTime
    let j : D → UnitS3 × Completion.PositiveTime := fun a => (a.1.val, a.2)
    let E := ASDGeometry.openEndMap (d := disk) e
    let q := (c w).val
    let C := chartAt (Model 4) q
    let χ := extChartAt (𝓡 3) w.1
    let V := fun (a : D) (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      (mfderiv Completion.ambientEndModel (𝓡 4) E (j a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    let t := extChartAt (𝓡 4) q
    let U := fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    (∀ a : D, 1 < a.2.val →
      Bijective (fun x : Model 3 × ℝ => V a x.1 x.2)) ∧
    ∀ (J : Model 4 → ℝ × Model 3) (y : Model 4), y ∈ C.target →
    ∀ a : D, 1 < a.2.val → a.1 ∈ (chartAt (Model 3) w.1).source →
      let d := fun (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
        (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) (V a v s) : Model 4)
      (∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ),
        fderiv ℝ J y (d v s) = (s, mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) →
      Bijective (fderiv ℝ J y) ∧
      Bijective (fun x : Model 3 × ℝ => d x.1 x.2) ∧
      (∀ (v : TangentSpace (𝓡 3) a.1) (s : ℝ), U y (d v s) = V a v s) ∧
      (∀ X : TangentSpace (𝓡 4) (C.symm y),
        ∃ v : TangentSpace (𝓡 3) a.1, ∃ s : ℝ, V a v s = X ∧
          fderiv ℝ J y (mfderiv (𝓡 4) (𝓡 4) C (C.symm y) X) =
            (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) ∧
      (∀ X : Model 4, ∃ v : TangentSpace (𝓡 3) a.1, ∃ s : ℝ,
        d v s = X ∧ U y X = V a v s ∧
        fderiv ℝ J y X = (s,mfderiv (𝓡 3) (𝓡 3) χ a.1 v)) ∧
      (let R : Model 3 →L[ℝ] Model 3 :=
         mfderivWithin (𝓡 3) (𝓡 3) χ.symm χ.target (χ a.1)
       ∀ X : Model 4,
         let v := R (fderiv ℝ J y X).2
         let s := (fderiv ℝ J y X).1
         d v s = X ∧ U y X = V a v s) ∧
      ∀ (β : TangentSpace (𝓡 4) (C.symm y) [⋀^Fin 2]→L[ℝ] ℝ)
        (F : Model 4 [⋀^Fin 2]→L[ℝ] ℂ),
        (Complex.ofRealCLM.compContinuousAlternatingMap β).compContinuousLinearMap (U y) = F ↔
          ∀ (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
            (β ![V a v s,V a u r] : ℂ) = F ![d v s,d u r] := signed_end_coordinates_resolve_every_physical_tangent.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndCoordinatesResolveEveryPhysicalTangent
