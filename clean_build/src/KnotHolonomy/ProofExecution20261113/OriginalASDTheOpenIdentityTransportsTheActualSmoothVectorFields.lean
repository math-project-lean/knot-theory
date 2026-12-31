import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.FullContracts20261013.ASDConfiguration
import Mathlib.Geometry.Manifold.VectorField.Pullback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle Function Manifold Filter Set
open scoped _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityTransportsTheActualSmoothVectorFields

section SmoothTransport

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
  [ChartedSpace (Model 4) U] [ChartedSpace (Model 4) V]
  [IsManifold (𝓡 4) ∞ U] [IsManifold (𝓡 4) ∞ V]

/-- One can use a specified inverse on the fibers of a smooth map, even when it
was constructed by differentiating a second map between different charts. -/
private theorem smooth_with_actual_inverse
    (f : U → V)
    (L : ∀ p : U, TangentSpace (𝓡 4) (f p) →L[ℝ] TangentSpace (𝓡 4) p)
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hRight : ∀ p, (mfderiv (𝓡 4) (𝓡 4) f p).comp (L p) =
      ContinuousLinearMap.id ℝ _)
    (hLeft : ∀ p, (L p).comp (mfderiv (𝓡 4) (𝓡 4) f p) =
      ContinuousLinearMap.id ℝ _)
    (X : ∀ x : V, TangentSpace (𝓡 4) x)
    (hX : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun x => (⟨x,X x⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun x => (⟨x,L x (X (f x))⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4)))) := by
  have hInvertible (x : U) : (mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (hRight x) (hLeft x)
  have hPull :
      _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X =
        fun x => L x (X (f x)) := by
    funext x
    change (mfderiv (𝓡 4) (𝓡 4) f x).inverse (X (f x)) = _
    rw [ContinuousLinearMap.inverse_eq (hRight x) (hLeft x)]
  have hOrder : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have h := ContMDiff.mpullback_vectorField
    (I := 𝓡 4) (I' := 𝓡 4) (V := X) (f := f)
    hX hf hInvertible hOrder
  rw [hPull] at h
  exact h

omit [IsManifold (𝓡 4) ∞ U] [IsManifold (𝓡 4) ∞ V] in
/-- The derivative uses the two preferred charts at the corresponding points.
No comparison of the actual chart choices occurs in this calculation. -/
private theorem chart_formula
    (f : U → V) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (p : U) :
    ∀ v : Model 4,
      mfderiv (𝓡 4) (𝓡 4) f p v =
        fderiv ℝ (fun z => chartAt (Model 4) (f p)
          (f ((chartAt (Model 4) p).symm z)))
          (chartAt (Model 4) p p) v := by
  intro v
  have h : MDifferentiableAt (𝓡 4) (𝓡 4) f p :=
    hf.mdifferentiableAt (x := p) (by simp)
  have hr : range (𝓡 4) = univ := range_id
  rw [mfderiv, ite_eq_left h, hr, fderivWithin_univ]
  rfl

omit [IsManifold (𝓡 4) ∞ U] [IsManifold (𝓡 4) ∞ V] in
/-- Directional differentiation of a scalar test commutes with composition.
The second derivative only needs differentiability of the first scalar
directional derivative at the image point. -/
private theorem directional_readings
    (f : U → V) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (a : V → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
    (X : ∀ x : U, TangentSpace (𝓡 4) x)
    (Y : ∀ y : V, TangentSpace (𝓡 4) y)
    (hXY : ∀ x, mfderiv (𝓡 4) (𝓡 4) f x (X x) = Y (f x)) :
    let b : V → ℝ := fun y => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) a y (Y y)
    let b' : U → ℝ := fun x => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (a ∘ f) x (X x)
    (∀ x, b' x = b (f x)) ∧
    (∀ x, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) b (f x) →
      ∀ v : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) 𝓘(ℝ,ℝ) b' x v =
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) b (f x) (mfderiv (𝓡 4) (𝓡 4) f x v)) := by
  intro b b'
  have hFirst (x : U) : b' x = b (f x) := by
    have h := mfderiv_comp x (ha.mdifferentiableAt (x := f x) (by simp))
      (hf.mdifferentiableAt (x := x) (by simp))
    change mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (a ∘ f) x (X x) = _
    exact (DFunLike.congr_fun h (X x)).trans
      (congrArg (fun w => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) a (f x) w) (hXY x))
  refine ⟨hFirst, ?_⟩
  intro x hb v
  have heq : b' = b ∘ f := funext hFirst
  rw [heq]
  exact DFunLike.congr_fun (mfderiv_comp x hb
    (hf.mdifferentiableAt (x := x) (by simp))) v

end SmoothTransport

section Inverse

/-- Work on a single underlying space with both charted space arguments
explicit. This keeps the intermediate manifold in the chain rule fixed. -/
private theorem opposite_identity_derivatives
    {Q : Type} [t : TopologicalSpace Q]
    (A B : ChartedSpace (Model 4) Q)
    (hAB : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) Q t A
      (Model 4) _ _ (Model 4) _ (𝓡 4) Q t B ∞ id)
    (hBA : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) Q t B
      (Model 4) _ _ (Model 4) _ (𝓡 4) Q t A ∞ id)
    (q : Q) :
    let Z := Model 4
    let I := 𝓡 4
    let F := @mfderiv ℝ _ Z _ _ Z _ I Q t A Z _ _ Z _ I Q t B id q
    let J := @mfderiv ℝ _ Z _ _ Z _ I Q t B Z _ _ Z _ I Q t A id q
    J.comp F = ContinuousLinearMap.id ℝ _ := by
  intro Z I F J
  have hComp := @mfderiv_comp ℝ _ Z _ _ Z _ I Q t A
    Z _ _ Z _ I Q t B Z _ _ Z _ I Q t A (id : Q → Q) q (id : Q → Q)
    (@ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I Q t B
      Z _ _ Z _ I Q t A id q ∞ hBA (by simp))
    (@ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I Q t A
      Z _ _ Z _ I Q t B id q ∞ hAB (by simp))
  let _ := A
  have hId : mfderiv I I (id : Q → Q) q = ContinuousLinearMap.id ℝ _ :=
    mfderiv_id
  exact hComp.symm.trans hId

/-- Apply an inverse on every fiber to the transported field. -/
private theorem recover_field
    {Q : Type} (F J : Q → Model 4 →L[ℝ] Model 4)
    (h : ∀ x, (J x).comp (F x) = ContinuousLinearMap.id ℝ _)
    (X : Q → Model 4) :
    (fun x => J x (F x (X x))) = X := by
  funext x
  exact DFunLike.congr_fun (h x) (X x)

/-- Retain a single family of equivalences so a frame can be transported
without any additional selection of inverses. -/
private theorem specified_equivalences
    {Q : Type} (F J : Q → Model 4 →L[ℝ] Model 4)
    (hF : ∀ x, (F x).comp (J x) = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ x, (J x).comp (F x) = ContinuousLinearMap.id ℝ _) :
    ∃ e : Q → Model 4 ≃L[ℝ] Model 4,
      (∀ x v, e x v = F x v) ∧
      (∀ x v, (e x).symm v = J x v) := by
  let e := fun x => ContinuousLinearEquiv.equivOfInverse' (F x) (J x) (hF x) (hJ x)
  exact ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩

end Inverse

private def field_regular (Q : Type) [TopologicalSpace Q] [ChartedSpace (Model 4) Q]
    [IsManifold (𝓡 4) ∞ Q] (X : Q → Model 4) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
    (fun q : Q => (⟨q,X q⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))

private def scalar_readings (U V : Type) [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace (Model 4) U] [ChartedSpace (Model 4) V]
    (f : U → V) (L : U → Model 4 →L[ℝ] Model 4)
    (transport : (U → Model 4) → V → Model 4) : Prop :=
  ∀ (a : V → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a →
    ∀ X : U → Model 4,
    let Y := transport X
    let b : V → ℝ := fun p => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) a p (Y p)
    let b' : U → ℝ := fun p => mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (a ∘ f) p (X p)
    (∀ p : U, b' p = b (f p)) ∧
    (∀ p : U, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) b (f p) →
      ∀ v : Model 4, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) b' p v =
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) b (f p) (L p v))

/-- Keep the common point type and its topology fixed throughout. The last
component of the input carries the inclusion identity as an opaque proposition. -/
private theorem pair_of_charts
    (Q : Type) [t : TopologicalSpace Q]
    (A B : ChartedSpace (Model 4) Q)
    (hA : @IsManifold ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) ∞ Q t A)
    (hB : @IsManifold ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) ∞ Q t B)
    {Incl : Prop}
    (hOpen :
      let Z := Model 4
      let I := 𝓡 4
      ∃ e : @Diffeomorph ℝ _ Z _ _ Z _ _ Z _ Z _ I I Q t B Q t A ∞,
        @Diffeomorph.toEquiv ℝ _ Z _ _ Z _ _ Z _ Z _ I I Q t B Q t A ∞ e =
          Equiv.refl Q ∧ Incl) :
    let Z := Model 4
    let I := 𝓡 4
    let D := fun q : Q => @mfderiv ℝ _ Z _ _ Z _ I Q t B Z _ _ Z _ I Q t A id q
    let R := fun q : Q => @mfderiv ℝ _ Z _ _ Z _ I Q t A Z _ _ Z _ I Q t B id q
    let c := fun q : Q => @chartAt Z _ Q t A q
    let c' := fun q : Q => @chartAt Z _ Q t B q
    let SA := @field_regular Q t A hA
    let SB := @field_regular Q t B hB
    @ContMDiff ℝ _ Z _ _ Z _ I Q _ A Z _ _ Z _ I Q _ B ∞ (id : Q → Q) ∧
    @ContMDiff ℝ _ Z _ _ Z _ I Q _ B Z _ _ Z _ I Q _ A ∞ (id : Q → Q) ∧
    (∀ q : Q, (R q).comp (D q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : Q, (D q).comp (R q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : Q, (R q).inverse = D q) ∧
    (∀ q : Q, (D q).inverse = R q) ∧
    (∃ e : Q → Z ≃L[ℝ] Z,
      (∀ q v, e q v = D q v) ∧
      (∀ q v, (e q).symm v = R q v)) ∧
    (∀ (q : Q) (v : Z),
      D q v = fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q) v) ∧
    (∀ (q : Q) (v : Z),
      R q v = fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q) v) ∧
    Incl ∧
    (∀ X' : Q → Z,
      SB X' →
      let X : Q → Z := fun p => D p (X' p)
      SA X ∧
        (fun p : Q => R p (X p)) = X') ∧
    (∀ X : Q → Z,
      SA X →
      let X' : Q → Z := fun p => R p (X p)
      SB X' ∧
        (fun p : Q => D p (X' p)) = X) ∧
    (∀ X' : Q → Z,
      SB X' ↔
      SA (fun p => D p (X' p))) ∧
    (∀ X : Q → Z,
      SA X ↔
      SB (fun p => R p (X p))) ∧
    (@scalar_readings Q Q t t B A id D (fun X p => D p (X p))) ∧
    (@scalar_readings Q Q t t A B id R (fun X p => R p (X p))) ∧
    (∀ q : Q,
      let J := fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q)
      let L := fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q)
      J.IsInvertible ∧ L.IsInvertible ∧ J.inverse = L ∧ L.inverse = J) := by
  intro Z I D R c c' SA SB
  obtain ⟨eOpen, heOpen, hIncl⟩ := hOpen
  have hAB : @ContMDiff ℝ _ Z _ _ Z _ I Q _ A Z _ _ Z _ I Q _ B ∞ (id : Q → Q) := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _
      I I Q _ B Q _ A ∞ eOpen
    rw [heOpen] at h
    exact h
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I Q _ B Z _ _ Z _ I Q _ A ∞ (id : Q → Q) := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _
      I I Q _ B Q _ A ∞ eOpen
    rw [heOpen] at h
    exact h
  have hRD (q : Q) : (R q).comp (D q) = ContinuousLinearMap.id ℝ _ :=
    opposite_identity_derivatives (Q := Q) B A hBA hAB q
  have hDR (q : Q) : (D q).comp (R q) = ContinuousLinearMap.id ℝ _ :=
    opposite_identity_derivatives (Q := Q) A B hAB hBA q
  have hInvR (q : Q) : (R q).inverse = D q :=
    ContinuousLinearMap.inverse_eq (hRD q) (hDR q)
  have hInvD (q : Q) : (D q).inverse = R q :=
    ContinuousLinearMap.inverse_eq (hDR q) (hRD q)
  have hEquiv := specified_equivalences (Q := Q) D R hDR hRD
  have hChartD (q : Q) (v : Z) :
      D q v = fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q) v :=
    @chart_formula Q Q t t B A (id : Q → Q) hBA q v
  have hChartR (q : Q) (v : Z) :
      R q v = fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q) v :=
    @chart_formula Q Q t t A B (id : Q → Q) hAB q v
  have hForward (X' : Q → Z)
      (hX' : SB X') :
      SA (fun p => D p (X' p)) :=
    @smooth_with_actual_inverse Q Q t t A B hA hB
      (id : Q → Q) D hAB hRD hDR X' hX'
  have hReverse (X : Q → Z)
      (hX : SA X) :
      SB (fun p => R p (X p)) :=
    @smooth_with_actual_inverse Q Q t t B A hB hA
      (id : Q → Q) R hBA hDR hRD X hX
  have hRecoverD (X' : Q → Z) :
      (fun p : Q => R p (D p (X' p))) = X' :=
    recover_field (Q := Q) D R hRD X'
  have hRecoverR (X : Q → Z) :
      (fun p : Q => D p (R p (X p))) = X :=
    recover_field (Q := Q) R D hDR X
  refine ⟨hAB, hBA, hRD, hDR, hInvR, hInvD, hEquiv, hChartD, hChartR,
    hIncl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X' hX' X
    exact ⟨hForward X' hX', hRecoverD X'⟩
  · intro X hX X'
    exact ⟨hReverse X hX, hRecoverR X⟩
  · intro X'
    refine ⟨hForward X', ?_⟩
    intro hX
    have h := hReverse (fun p => D p (X' p)) hX
    rw [hRecoverD X'] at h
    exact h
  · intro X
    refine ⟨hReverse X, ?_⟩
    intro hX'
    have h := hForward (fun p => R p (X p)) hX'
    rw [hRecoverR X] at h
    exact h
  · unfold scalar_readings
    intro a ha X' X b b'
    exact @directional_readings Q Q t t B A
      (id : Q → Q) hBA a ha X' X (fun _ => rfl)
  · unfold scalar_readings
    intro a ha X X' b' b
    exact @directional_readings Q Q t t A B
      (id : Q → Q) hAB a ha X X' (fun _ => rfl)
  · intro q J L
    have hJ : J = (D q : Z →L[ℝ] Z) := by
      apply ContinuousLinearMap.ext
      intro v
      exact (hChartD q v).symm
    have hL : L = (R q : Z →L[ℝ] Z) := by
      apply ContinuousLinearMap.ext
      intro v
      exact (hChartR q v).symm
    rw [hJ, hL]
    exact ⟨ContinuousLinearMap.IsInvertible.of_inverse (hDR q) (hRD q),
      ContinuousLinearMap.IsInvertible.of_inverse (hRD q) (hDR q),
      hInvD q, hInvR q⟩

/-- Identify the real tangent bundles over the open complement by the
derivative of the literal identity. Its coordinate formula, compatibility
with the inclusions and action on both spaces of smooth fields are simultaneous. -/
theorem the_open_identity_transports_the_actual_smooth_vector_fields :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d),
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let D := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let R := fun q : P =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P (ASDGeometry.complementTopology G)
        (ASDGeometry.complementCharts G) Z _ _ Z _ (𝓡 4) P'
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G') (id : P → P') q
    let A := ASDGeometry.complementCharts G
    let B := ASDGeometry.complementCharts G'
    let W := Completion.Ambient d
    let I := 𝓡 4
    let c := fun q : P => chartAt Z q
    let c' := fun q : P' => chartAt Z q
    @ContMDiff ℝ _ Z _ _ Z _ I P _ A Z _ _ Z _ I P' _ B ∞ (id : P → P') ∧
    @ContMDiff ℝ _ Z _ _ Z _ I P' _ B Z _ _ Z _ I P _ A ∞ (id : P' → P) ∧
    (∀ q : P', (R q).comp (D q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : P, (D q).comp (R q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : P', (R q).inverse = D q) ∧
    (∀ q : P, (D q).inverse = R q) ∧
    (∃ e : P' → Z ≃L[ℝ] Z,
      (∀ q v, e q v = D q v) ∧
      (∀ q v, (e q).symm v = R q v)) ∧
    (∀ (q : P') (v : Z),
      D q v = fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q) v) ∧
    (∀ (q : P) (v : Z),
      R q v = fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q) v) ∧
    (∀ q : P',
      (@mfderiv ℝ _ Z _ _ Z _ I P _ A
        Z _ _ Z _ I W _ G.ambientCharts (Subtype.val : P → W) q).comp (D q) =
      (@mfderiv ℝ _ Z _ _ Z _ I W _ G'.ambientCharts
        Z _ _ Z _ I W _ G.ambientCharts (id : W → W) q.val).comp
        (@mfderiv ℝ _ Z _ _ Z _ I P' _ B
          Z _ _ Z _ I W _ G'.ambientCharts (Subtype.val : P' → W) q)) ∧
    (∀ X' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' →
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      ASDConfiguration.SmoothVectorField (G := G) X ∧
        (fun p : P' => R p (X p)) = X') ∧
    (∀ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X →
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      ASDConfiguration.SmoothVectorField (G := G') X' ∧
        (fun p : P => D p (X' p)) = X) ∧
    (∀ X' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' ↔
      ASDConfiguration.SmoothVectorField (G := G) (fun p => D p (X' p))) ∧
    (∀ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X ↔
      ASDConfiguration.SmoothVectorField (G := G') (fun p => R p (X p))) ∧
    (∀ (a : P → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ a →
      ∀ X' : ASDConfiguration.VectorField (G := G'),
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      let b : P → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) a p (X p)
      let b' : P' → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) (a ∘ (id : P' → P)) p (X' p)
      (∀ p : P', b' p = b p) ∧
      (∀ p : P', MDifferentiableAt I 𝓘(ℝ,ℝ) b ((id : P' → P) p) →
        ∀ v : Z, mfderiv I 𝓘(ℝ,ℝ) b' p v = mfderiv I 𝓘(ℝ,ℝ) b p (D p v))) ∧
    (∀ (a : P' → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ a →
      ∀ X : ASDConfiguration.VectorField (G := G),
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      let b' : P' → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) a p (X' p)
      let b : P → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) (a ∘ (id : P → P')) p (X p)
      (∀ p : P, b p = b' p) ∧
      (∀ p : P, MDifferentiableAt I 𝓘(ℝ,ℝ) b' ((id : P → P') p) →
        ∀ v : Z, mfderiv I 𝓘(ℝ,ℝ) b p v = mfderiv I 𝓘(ℝ,ℝ) b' p (R p v))) ∧
    (∀ q : P',
      let J := fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q)
      let L := fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q)
      J.IsInvertible ∧ L.IsInvertible ∧ J.inverse = L ∧ L.inverse = J) := by
  intro K d G G' hAtlas
  have hOpen :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      (Completion.Ambient d) G.ambientCharts G'.ambientCharts G.complementOpen
      G.ambientManifold G'.ambientManifold hAtlas
  have h := pair_of_charts (ASDGeometry.Complement G)
    (ASDGeometry.complementCharts G) (ASDGeometry.complementCharts G')
    (ASDGeometry.complementManifold G) (ASDGeometry.complementManifold G') hOpen
  exact h

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G G' : Completion.Geometry d),
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    let Z := Model 4
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let D := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    let R := fun q : P =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P (ASDGeometry.complementTopology G)
        (ASDGeometry.complementCharts G) Z _ _ Z _ (𝓡 4) P'
        (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G') (id : P → P') q
    let A := ASDGeometry.complementCharts G
    let B := ASDGeometry.complementCharts G'
    let W := Completion.Ambient d
    let I := 𝓡 4
    let c := fun q : P => chartAt Z q
    let c' := fun q : P' => chartAt Z q
    @ContMDiff ℝ _ Z _ _ Z _ I P _ A Z _ _ Z _ I P' _ B ∞ (id : P → P') ∧
    @ContMDiff ℝ _ Z _ _ Z _ I P' _ B Z _ _ Z _ I P _ A ∞ (id : P' → P) ∧
    (∀ q : P', (R q).comp (D q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : P, (D q).comp (R q) = ContinuousLinearMap.id ℝ _) ∧
    (∀ q : P', (R q).inverse = D q) ∧
    (∀ q : P, (D q).inverse = R q) ∧
    (∃ e : P' → Z ≃L[ℝ] Z,
      (∀ q v, e q v = D q v) ∧
      (∀ q v, (e q).symm v = R q v)) ∧
    (∀ (q : P') (v : Z),
      D q v = fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q) v) ∧
    (∀ (q : P) (v : Z),
      R q v = fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q) v) ∧
    (∀ q : P',
      (@mfderiv ℝ _ Z _ _ Z _ I P _ A
        Z _ _ Z _ I W _ G.ambientCharts (Subtype.val : P → W) q).comp (D q) =
      (@mfderiv ℝ _ Z _ _ Z _ I W _ G'.ambientCharts
        Z _ _ Z _ I W _ G.ambientCharts (id : W → W) q.val).comp
        (@mfderiv ℝ _ Z _ _ Z _ I P' _ B
          Z _ _ Z _ I W _ G'.ambientCharts (Subtype.val : P' → W) q)) ∧
    (∀ X' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' →
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      ASDConfiguration.SmoothVectorField (G := G) X ∧
        (fun p : P' => R p (X p)) = X') ∧
    (∀ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X →
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      ASDConfiguration.SmoothVectorField (G := G') X' ∧
        (fun p : P => D p (X' p)) = X) ∧
    (∀ X' : ASDConfiguration.VectorField (G := G'),
      ASDConfiguration.SmoothVectorField (G := G') X' ↔
      ASDConfiguration.SmoothVectorField (G := G) (fun p => D p (X' p))) ∧
    (∀ X : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField (G := G) X ↔
      ASDConfiguration.SmoothVectorField (G := G') (fun p => R p (X p))) ∧
    (∀ (a : P → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ a →
      ∀ X' : ASDConfiguration.VectorField (G := G'),
      let X : ASDConfiguration.VectorField (G := G) := fun p => D p (X' p)
      let b : P → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) a p (X p)
      let b' : P' → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) (a ∘ (id : P' → P)) p (X' p)
      (∀ p : P', b' p = b p) ∧
      (∀ p : P', MDifferentiableAt I 𝓘(ℝ,ℝ) b ((id : P' → P) p) →
        ∀ v : Z, mfderiv I 𝓘(ℝ,ℝ) b' p v = mfderiv I 𝓘(ℝ,ℝ) b p (D p v))) ∧
    (∀ (a : P' → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ a →
      ∀ X : ASDConfiguration.VectorField (G := G),
      let X' : ASDConfiguration.VectorField (G := G') := fun p => R p (X p)
      let b' : P' → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) a p (X' p)
      let b : P → ℝ := fun p => mfderiv I 𝓘(ℝ,ℝ) (a ∘ (id : P → P')) p (X p)
      (∀ p : P, b p = b' p) ∧
      (∀ p : P, MDifferentiableAt I 𝓘(ℝ,ℝ) b' ((id : P → P') p) →
        ∀ v : Z, mfderiv I 𝓘(ℝ,ℝ) b p v = mfderiv I 𝓘(ℝ,ℝ) b' p (R p v))) ∧
    (∀ q : P',
      let J := fderiv ℝ (fun z => c q ((c' q).symm z)) (c' q q)
      let L := fderiv ℝ (fun z => c' q ((c q).symm z)) (c q q)
      J.IsInvertible ∧ L.IsInvertible ∧ J.inverse = L ∧ L.inverse = J) := the_open_identity_transports_the_actual_smooth_vector_fields

end KnotHolonomy.ProofExecution20261113.OriginalASDTheOpenIdentityTransportsTheActualSmoothVectorFields
