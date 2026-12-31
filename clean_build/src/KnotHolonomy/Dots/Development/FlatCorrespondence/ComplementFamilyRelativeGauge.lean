import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementCollarPeripheral
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarRelativeGaugeConnection

/-! Genuine parameter restrictions of the actual original family and its constructed relative collar gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] complement_locallyPathConnected

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  (ρ : S → (FundamentalGroup (Complement K) b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (A0 : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA0 : ∀ x v, A0 x v ∈ su2)
  (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
  (hflat0 : ∀ x, complementCurvature K A0 x = 0)
  (hhol0 : complementFlatHolonomy K A0 hA0 hreg0 hflat0 b = ρ ⟨0, h0⟩)

variable (η : Path.Homotopic.Quotient b (collarComplementCover K 0))
  {T : Type*} [TopologicalSpace T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H') [ChartedSpace H' T]
  (f : T → S)

/-- The already constructed actual cover frame restricted through a genuine
parameter map. No original connection is changed by this definition. -/
def complementParametrizedCollarFrame (z : CollarLogCoordinates × T) : SU2 :=
  complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (z.1, f z.2)

theorem complementParametrizedCollarFrame_contMDiff
    (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f z : Matrix2)) :=
  (complementFamilyCollarFrame_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η).comp
    (contMDiff_fst.prodMk (hf.comp contMDiff_snd))

/-- The actual restricted frame satisfies the genuine twice-pulled native
PDE, by differentiating the literal composite collar map. -/
theorem complementParametrizedCollarFrame_mvfderiv (t : T) (w : CollarLogCoordinates)
    (v : TangentSpace 𝓘(ℝ, CollarLogCoordinates) w) :
    mvfderiv 𝓘(ℝ, CollarLogCoordinates)
      (fun y => (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (y, t) : Matrix2)) w v =
      -(manifoldPullback 𝓘(ℝ, CollarLogCoordinates) sourceModel
        (manifoldPullback sourceModel (𝓡 3)
          (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 (f t)) (collarTubeMap K))
        (collarOpenCover (innerRadius K) (innerRadius_pos K)) w v *
        (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (w, t) : Matrix2)) := by
  rw [nativeMatrixPullback_comp_at 𝓘(ℝ, CollarLogCoordinates) sourceModel (𝓡 3) _ _ _
    (((collarOpenCover_contMDiff _ _) w).mdifferentiableAt (by simp))
    (((collarTubeMap_contMDiff K) _).mdifferentiableAt (by simp))]
  exact complementFamilyCollarFrame_mvfderiv K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (f t) w v

variable (t0 : T) (hf0 : f t0 = ⟨0, h0⟩) (θ α : T → ℝ)
  (hθval : ∀ t, ρ (f t) (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K))) = Family.SU2Characters.meridian (θ t))
  (hαval : ∀ t, ρ (f t) (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass) =
        Family.SU2Characters.meridian (α t))

include hθval in
theorem complementParametrizedCollarFrame_meridian (w : CollarLogCoordinates) (t : T) :
    complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f
      (w + (0, (0, 2 * Real.pi)), t) =
      complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (w, t) *
        Family.SU2Characters.meridian (θ t) := by
  have he := complementFamilyCollarFrame_deck K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
    collarMeridianDeck (collarComplementCover_meridian_period K) w (f t)
  rw [collarBasedDeckClass_meridian, hθval] at he
  exact he

include hαval in
theorem complementParametrizedCollarFrame_longitude (w : CollarLogCoordinates) (t : T) :
    complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f
      (w + (2 * Real.pi, (0, 0)), t) =
      complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (w, t) *
        Family.SU2Characters.meridian (α t) := by
  have he := complementFamilyCollarFrame_deck K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
    collarLongitudeDeck (collarComplementCover_longitude_period K) w (f t)
  rw [collarBasedDeckClass_longitude, hαval] at he
  exact he

include hf0 in
theorem complementParametrizedCollarFrame_initial_commutes_H
    (hH : ∀ x v, A0 x v * H = H * A0 x v) (w : CollarLogCoordinates) :
    (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (w, t0) : Matrix2) * H =
      H * (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f (w, t0) : Matrix2) := by
  unfold complementParametrizedCollarFrame
  rw [hf0]
  exact complementFamilyCollarFrame_initial_commutes_H K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η hH w

/-- Actual relative full-SU2 gauge on the genuine collar and parameter domain. -/
def complementFamilyRelativeCollarGauge : collarSourceOpen (innerRadius K) × T → SU2 :=
  collarRelativeGauge t0 θ α
    (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f) (innerRadius K)

@[simp] theorem complementFamilyRelativeCollarGauge_initial (x : collarSourceOpen (innerRadius K)) :
    complementFamilyRelativeCollarGauge K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f t0 θ α (x, t0) = 1 :=
  collarRelativeGauge_initial t0 θ α _ _ x

include hθval hαval in
theorem complementFamilyRelativeCollarGauge_contMDiff
    (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α) :
    ContMDiff (sourceModel.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (complementFamilyRelativeCollarGauge K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f t0 θ α z : Matrix2)) :=
  collarRelativeGauge_contMDiff t0 θ α _
    (complementParametrizedCollarFrame_longitude K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f α hαval)
    (complementParametrizedCollarFrame_meridian K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f θ hθval)
    J _ (innerRadius_pos K) hθ hα
    (complementParametrizedCollarFrame_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η J f hf)

include hθval hαval hf0 in
/-- The actual original family, restricted through a genuine parameter map,
has the exact native baseline-relative collar equation. All frame and cover
inputs are discharged by the constructed original family. -/
theorem complementFamilyRelativeCollarGauge_transform
    (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α)
    (hH : ∀ x v, A0 x v * H = H * A0 x v)
    (t : T) (x : collarSourceOpen (innerRadius K)) (v : TangentSpace sourceModel x) :
    manifoldGaugeTransform sourceModel
      (manifoldPullback sourceModel (𝓡 3)
        (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 (f t)) (collarTubeMap K))
      (fun y => complementFamilyRelativeCollarGauge K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f t0 θ α (y, t)) x v =
      manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K) x v -
        collarPhaseDifferenceCovector (innerRadius K) t0 θ α t x v • H := by
  have he := collarRelativeGauge_transform t0 θ α
    (complementParametrizedCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f)
    J (innerRadius K) (innerRadius_pos K)
    (fun t => manifoldPullback sourceModel (𝓡 3)
      (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 (f t)) (collarTubeMap K))
    (complementParametrizedCollarFrame_longitude K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f α hαval)
    (complementParametrizedCollarFrame_meridian K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f θ hθval)
    hθ hα
    (complementParametrizedCollarFrame_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η J f hf)
    (complementParametrizedCollarFrame_mvfderiv K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f)
    (complementParametrizedCollarFrame_initial_commutes_H K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η f t0 hf0 hH)
    t x v
  simpa only [complementFamilyRelativeCollarGauge, hf0,
    complementBasedFamilyForm_initial K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0] using! he

end KnotHolonomy.Dots.Development.FlatCorrespondence
