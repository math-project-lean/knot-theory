import KnotHolonomy.Unknotting.DiagramEquivalence.CuspBlowup
import KnotHolonomy.Unknotting.DiagramEquivalence.GenericPlanarMovie
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Actual normalization of ordinary cusp jets

Two independent actual source-jet vectors define a genuine continuous linear
coordinate equivalence of the plane. Independence of the time/source jet and
the second source jet proves that the transformed mixed y component is nonzero.
An explicit nonzero time scale then supplies all hypotheses of CuspBlowup.
The time scale can be negative; no orientation-preserving time assertion or
fixed Reidemeister template/collar theorem is inferred.
-/

noncomputable section
open Function Set Module
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspNormalization
open CuspBlowup

/-- An actual independent planar frame is an actual basis. -/
def frameBasis (v w : Plane) (h : LinearIndependent ℝ ![v, w]) : Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank h (by simp [Plane])

@[simp] theorem frameBasis_apply (v w : Plane) (h : LinearIndependent ℝ ![v, w]) (i : Fin 2) :
    frameBasis v w h i = ![v, w] i := by simp [frameBasis]

private theorem targetFrame_independent : LinearIndependent ℝ (![![2, 0], ![0, 6]] : Fin 2 → Plane) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun v : Plane => v 0) hg
  have h1 := congrArg (fun v : Plane => v 1) hg
  simp [Fin.sum_univ_succ] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- The genuine coordinate equivalence sending the second/third source vectors to the normalized axes. -/
def normalizingCLE (v₂ v₃ : Plane) (h : LinearIndependent ℝ ![v₂, v₃]) : Plane ≃L[ℝ] Plane :=
  ((frameBasis v₂ v₃ h).equiv
    (frameBasis ![2, 0] ![0, 6] targetFrame_independent) (Equiv.refl (Fin 2))).toContinuousLinearEquiv

@[simp] theorem normalizingCLE_second (v₂ v₃ : Plane) (h : LinearIndependent ℝ ![v₂, v₃]) :
    normalizingCLE v₂ v₃ h v₂ = ![2, 0] := by
  change (frameBasis v₂ v₃ h).equiv
    (frameBasis ![2, 0] ![0, 6] targetFrame_independent) (Equiv.refl (Fin 2)) v₂ = _
  simpa only [frameBasis_apply, Equiv.refl_apply, Matrix.cons_val_zero] using
    (frameBasis v₂ v₃ h).equiv_apply (0 : Fin 2)
      (frameBasis ![2, 0] ![0, 6] targetFrame_independent) (Equiv.refl (Fin 2))

@[simp] theorem normalizingCLE_third (v₂ v₃ : Plane) (h : LinearIndependent ℝ ![v₂, v₃]) :
    normalizingCLE v₂ v₃ h v₃ = ![0, 6] := by
  change (frameBasis v₂ v₃ h).equiv
    (frameBasis ![2, 0] ![0, 6] targetFrame_independent) (Equiv.refl (Fin 2)) v₃ = _
  simpa only [frameBasis_apply, Equiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using
    (frameBasis v₂ v₃ h).equiv_apply (1 : Fin 2)
      (frameBasis ![2, 0] ![0, 6] targetFrame_independent) (Equiv.refl (Fin 2))

/-- Ordinary time/source transversality forces a nonzero transformed mixed y component. -/
theorem normalizingCLE_time_y_ne_zero (vₜ v₂ v₃ : Plane)
    (hₜ : LinearIndependent ℝ ![vₜ, v₂]) (h₂₃ : LinearIndependent ℝ ![v₂, v₃]) :
    normalizingCLE v₂ v₃ h₂₃ vₜ 1 ≠ 0 := by
  intro hy
  let A := normalizingCLE v₂ v₃ h₂₃
  have hA : A v₂ = ![2, 0] := normalizingCLE_second v₂ v₃ h₂₃
  have hrel : (2 : ℝ) • vₜ + (-(A vₜ 0)) • v₂ = 0 := by
    apply A.injective
    rw [map_add, map_smul, map_smul, map_zero]
    funext i
    fin_cases i
    · change (2 : ℝ) * A vₜ 0 + (-(A vₜ 0)) * A v₂ 0 = 0
      rw [hA]
      simp only [Matrix.cons_val_zero]
      ring
    · change (2 : ℝ) * A vₜ 1 + (-(A vₜ 0)) * A v₂ 1 = 0
      rw [show A vₜ 1 = 0 from hy, hA]
      simp
  have hc := (hₜ.eq_zero_of_pair hrel).1
  norm_num at hc

/-- Actual time rescaling and linear target-coordinate change. -/
def transform (γ : ℝ × ℝ → Plane) (L : Plane →L[ℝ] Plane) (κ : ℝ) (p : ℝ × ℝ) : Plane :=
  L (γ (κ * p.1, p.2))

theorem transform_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] Plane) (κ : ℝ) : ContDiff ℝ ∞ (transform γ L κ) :=
  L.contDiff.comp (hγ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))

/-- Source partials are transported without a source scaling factor. -/
theorem partialS_transform {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] Plane) (κ : ℝ) (p : ℝ × ℝ) :
    partialS (transform γ L κ) p = L (partialS γ (κ * p.1, p.2)) := by
  have hl := hasDerivAt_spatial (transform_contDiff hγ L κ) p.1 p.2
  have hr := L.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_spatial hγ (κ * p.1) p.2)
  exact hl.unique (by simpa only [transform, Function.comp_def] using! hr)

/-- Time partials acquire precisely the actual scalar time factor. -/
theorem partialT_transform {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] Plane) (κ : ℝ) (p : ℝ × ℝ) :
    partialT (transform γ L κ) p = κ • L (partialT γ (κ * p.1, p.2)) := by
  have hi : HasDerivAt (fun u : ℝ => κ * u) κ p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul κ
  have hγt := (hasDerivAt_time hγ (κ * p.1) p.2).scomp
    (h := fun u : ℝ => κ * u) p.1 hi
  have hr := L.hasFDerivAt.comp_hasDerivAt p.1 hγt
  have hl := hasDerivAt_time (transform_contDiff hγ L κ) p.1 p.2
  exact hl.unique (by simpa only [transform, Function.comp_def, map_smul] using! hr)

theorem partialS_iterate_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (n : ℕ) :
    ContDiff ℝ ∞ (partialS^[n] γ) := by
  induction n with
  | zero => exact hγ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact partialS_contDiff ih

/-- Every iterated actual source partial obeys the genuine linear coordinate-change rule. -/
theorem partialS_iterate_transform {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] Plane) (κ : ℝ) (n : ℕ) :
    partialS^[n] (transform γ L κ) = transform (partialS^[n] γ) L κ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext (partialS_transform (partialS_iterate_contDiff hγ n) L κ)

/-- The actual mixed time/source jets also acquire exactly the time scale. -/
theorem partialT_partialS_iterate_transform {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ)
    (L : Plane →L[ℝ] Plane) (κ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    partialT (partialS^[n] (transform γ L κ)) p =
      κ • L (partialT (partialS^[n] γ) (κ * p.1, p.2)) := by
  rw [partialS_iterate_transform hγ L κ n]
  exact partialT_transform (partialS_iterate_contDiff hγ n) L κ p

def timeSourceJet (γ : ℝ × ℝ → Plane) : Plane := partialT (partialS γ) (0, 0)
def secondSourceJet (γ : ℝ × ℝ → Plane) : Plane := partialS (partialS γ) (0, 0)
def thirdSourceJet (γ : ℝ × ℝ → Plane) : Plane := partialS (partialS (partialS γ)) (0, 0)

/-- Ordinary RI jet hypotheses, using actual partials and independence only. -/
structure OrdinaryCusp (γ : ℝ × ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ γ
  critical : partialS γ (0, 0) = 0
  time_second : LinearIndependent ℝ ![timeSourceJet γ, secondSourceJet γ]
  second_third : LinearIndependent ℝ ![secondSourceJet γ, thirdSourceJet γ]

variable {γ : ℝ × ℝ → Plane}

/-- The actual target-plane coordinate change derived from the ordinary source jets. -/
def spaceChange (h : OrdinaryCusp γ) : Plane ≃L[ℝ] Plane :=
  normalizingCLE (secondSourceJet γ) (thirdSourceJet γ) h.second_third

/-- The actual transformed time/source coefficient cannot vanish. -/
theorem transformed_mixed_y_ne_zero (h : OrdinaryCusp γ) : spaceChange h (timeSourceJet γ) 1 ≠ 0 :=
  normalizingCLE_time_y_ne_zero _ _ _ h.time_second h.second_third

/-- Explicit time scale; its sign is retained rather than assumed positive. -/
def timeScale (h : OrdinaryCusp γ) : ℝ := -1 / spaceChange h (timeSourceJet γ) 1

theorem timeScale_ne_zero (h : OrdinaryCusp γ) : timeScale h ≠ 0 :=
  div_ne_zero (by norm_num) (transformed_mixed_y_ne_zero h)

theorem timeScale_sign (h : OrdinaryCusp γ) : timeScale h < 0 ∨ 0 < timeScale h :=
  lt_or_gt_of_ne (timeScale_ne_zero h)

@[simp] theorem timeScale_mul_mixed_y (h : OrdinaryCusp γ) :
    timeScale h * spaceChange h (timeSourceJet γ) 1 = -1 :=
  div_mul_cancel₀ _ (transformed_mixed_y_ne_zero h)

/-- The actually transformed family, with no value/center translation required. -/
def normalizedFamily (h : OrdinaryCusp γ) : ℝ × ℝ → Plane :=
  transform γ (spaceChange h).toContinuousLinearMap (timeScale h)

theorem normalizedFamily_contDiff (h : OrdinaryCusp γ) : ContDiff ℝ ∞ (normalizedFamily h) :=
  transform_contDiff h.smooth _ _

/-- Ordinary independent actual cusp jets imply all actual NormalizedCusp hypotheses. -/
theorem normalizedFamily_normalized (h : OrdinaryCusp γ) : NormalizedCusp (normalizedFamily h) := by
  have h₁ : partialS (normalizedFamily h) =
      transform (partialS γ) (spaceChange h).toContinuousLinearMap (timeScale h) :=
    funext (partialS_transform h.smooth _ _)
  have h₂ : partialS (partialS (normalizedFamily h)) =
      transform (partialS (partialS γ)) (spaceChange h).toContinuousLinearMap (timeScale h) := by
    rw [h₁]
    exact funext (partialS_transform (partialS_contDiff h.smooth) _ _)
  have h₃ : partialS (partialS (partialS (normalizedFamily h))) =
      transform (partialS (partialS (partialS γ))) (spaceChange h).toContinuousLinearMap (timeScale h) := by
    rw [h₂]
    exact funext (partialS_transform (partialS_contDiff (partialS_contDiff h.smooth)) _ _)
  refine ⟨normalizedFamily_contDiff h, ?_, ?_, ?_, ?_⟩
  · rw [h₁]
    simp [transform, h.critical]
  · rw [h₂]
    simpa only [transform, mul_zero, secondSourceJet, spaceChange, ContinuousLinearEquiv.coe_coe] using!
      normalizingCLE_second (secondSourceJet γ) (thirdSourceJet γ) h.second_third
  · rw [h₃]
    have he := congrFun (normalizingCLE_third (secondSourceJet γ) (thirdSourceJet γ) h.second_third) 1
    simpa only [transform, mul_zero, thirdSourceJet, spaceChange,
      Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearEquiv.coe_coe] using! he
  · rw [h₁, partialT_transform (partialS_contDiff h.smooth)]
    simpa only [mul_zero, Pi.smul_apply, smul_eq_mul, timeSourceJet, ContinuousLinearEquiv.coe_coe] using! timeScale_mul_mixed_y h

/-- Actual linear/time normalization exists for every ordinary cusp, and time orientation is explicit. -/
theorem exists_normalization (h : OrdinaryCusp γ) :
    ∃ (A : Plane ≃L[ℝ] Plane) (κ : ℝ), κ ≠ 0 ∧
      A (secondSourceJet γ) = ![2, 0] ∧ A (thirdSourceJet γ) = ![0, 6] ∧
      NormalizedCusp (transform γ A.toContinuousLinearMap κ) :=
  ⟨spaceChange h, timeScale h, timeScale_ne_zero h,
    normalizingCLE_second _ _ h.second_third, normalizingCLE_third _ _ h.second_third,
    normalizedFamily_normalized h⟩

/-- The actual smooth weighted family for an ordinary cusp after the constructed coordinates. -/
def normalizedWeightedFamily (h : OrdinaryCusp γ) : Variables → Plane :=
  weightedFamily (normalizedFamily h)

theorem normalizedWeightedFamily_contDiff (h : OrdinaryCusp γ) :
    ContDiff ℝ ∞ (normalizedWeightedFamily h) := weightedFamily_contDiff (normalizedFamily_contDiff h)

theorem normalizedWeightedFamily_zero (h : OrdinaryCusp γ) (τ u : ℝ) :
    normalizedWeightedFamily h (0, τ, u) = ![u^2, u^3 - τ*u] :=
  weightedFamily_zero (normalizedFamily_normalized h) τ u

/-- The named weighted family agrees with the literal quotient in the constructed A/κ coordinates. -/
theorem normalizedWeightedFamily_division (h : OrdinaryCusp γ) (δ τ u : ℝ) (hδ : δ ≠ 0) :
    normalizedWeightedFamily h (δ, τ, u) =
      ![((spaceChange h (γ (timeScale h * (δ^2 * τ), δ*u))) 0 -
          (spaceChange h (γ (timeScale h * (δ^2 * τ), 0))) 0) / δ^2,
        ((spaceChange h (γ (timeScale h * (δ^2 * τ), δ*u))) 1 -
          (spaceChange h (γ (timeScale h * (δ^2 * τ), 0))) 1) / δ^3] :=
  weightedFamily_division (normalizedFamily_normalized h) δ τ u hδ
/-- General ordinary cusps have an actual smooth weighted normal family; no normalized-jet,
quotient-extension, fixed-template, or collar equivalence is assumed. -/
theorem exists_weighted_blowup_of_ordinaryCusp (h : OrdinaryCusp γ) :
    ∃ (A : Plane ≃L[ℝ] Plane) (κ : ℝ), κ ≠ 0 ∧
      ∃ B : Variables → Plane, ContDiff ℝ ∞ B ∧
        (∀ δ τ u : ℝ, δ ≠ 0 → B (δ, τ, u) =
          ![((A (γ (κ * (δ^2 * τ), δ*u))) 0 - (A (γ (κ * (δ^2 * τ), 0))) 0) / δ^2,
            ((A (γ (κ * (δ^2 * τ), δ*u))) 1 - (A (γ (κ * (δ^2 * τ), 0))) 1) / δ^3]) ∧
        (∀ τ u : ℝ, B (0, τ, u) = ![u^2, u^3 - τ*u]) := by
  obtain ⟨B, hB, hdivision, hzero⟩ := exists_weighted_blowup (normalizedFamily_normalized h)
  exact ⟨spaceChange h, timeScale h, timeScale_ne_zero h, B, hB, hdivision, hzero⟩

private def coordinateFrame : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

private theorem coordinateFrame_independent : LinearIndependent ℝ coordinateFrame := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg Prod.fst hg
  have h1 := congrArg Prod.snd hg
  simp [coordinateFrame, Fin.sum_univ_succ] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- Actual velocity-test submersivity implies the actual time/source two-jet independence. -/
theorem ordinaryCusp_of_velocity_submersion {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F) (hzero : partialS F (0, 0) = 0)
    (hsub : Surjective (fderiv ℝ (partialS F) (0, 0)))
    (hjet : LinearIndependent ℝ ![secondSourceJet F, thirdSourceJet F]) : OrdinaryCusp F := by
  let L := fderiv ℝ (partialS F) (0, 0)
  have hi : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Plane, Module.finrank_prod]) (f := L.toLinearMap)).mpr hsub
  have hli := coordinateFrame_independent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have he : L.toLinearMap ∘ coordinateFrame = ![timeSourceJet F, secondSourceJet F] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hli
  exact ⟨hF, hzero, hli, hjet⟩

private theorem plane_pair_independent_of_det_ne_zero {v w : Plane}
    (hd : GenericPlanarMovie.detPlane v w ≠ 0) : LinearIndependent ℝ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hx := congrArg (fun z : Plane => z 0) hg
  have hy := congrArg (fun z : Plane => z 1) hg
  simp [Fin.sum_univ_succ] at hx hy
  have h0 : g 0 * GenericPlanarMovie.detPlane v w = 0 := by
    dsimp only [GenericPlanarMovie.detPlane]
    linear_combination w 1 * hx - w 0 * hy
  have h1 : g 1 * GenericPlanarMovie.detPlane v w = 0 := by
    dsimp only [GenericPlanarMovie.detPlane]
    linear_combination v 0 * hy - v 1 * hx
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hd
  · exact (mul_eq_zero.mp h1).resolve_right hd

/-- The actual generic planar movie jets after translating one event to the source origin. -/
def centeredMovieJet (H : PlanarMovieJets.Homotopy) (a : PlanarMovieJets.Param)
    (x : PlanarMovieJets.AngleConfig 1) (n : ℕ) (p : ℝ × ℝ) : Plane :=
  PlanarMovieJets.planeJet H n (a, (x.1 + p.1, x.2 0 + p.2))

/-- The literal projected family around the given actual RI event. -/
abbrev centeredPlanarMovie (H : PlanarMovieJets.Homotopy) (a : PlanarMovieJets.Param)
    (x : PlanarMovieJets.AngleConfig 1) : ℝ × ℝ → Plane := centeredMovieJet H a x 0

@[simp] theorem centeredPlanarMovie_apply (H : PlanarMovieJets.Homotopy) (a : PlanarMovieJets.Param)
    (x : PlanarMovieJets.AngleConfig 1) (t s : ℝ) :
    centeredPlanarMovie H a x (t, s) =
      GenericPlanarMovie.planeFamily H a (x.1 + t) (Circle.exp (x.2 0 + s)) := rfl

theorem centeredMovieJet_contDiff {H : PlanarMovieJets.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarMovieJets.Space) ∞ H)
    (a : PlanarMovieJets.Param) (x : PlanarMovieJets.AngleConfig 1) (n : ℕ) :
    ContDiff ℝ ∞ (centeredMovieJet H a x n) :=
  (PlanarMovieJets.planeJet_contDiff hH n).comp
    (contDiff_const.prodMk ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)))

/-- Translation retains the actual source-jet recursion, at every order. -/
theorem partialS_centeredMovieJet {H : PlanarMovieJets.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarMovieJets.Space) ∞ H)
    (a : PlanarMovieJets.Param) (x : PlanarMovieJets.AngleConfig 1) (n : ℕ) :
    partialS (centeredMovieJet H a x n) = centeredMovieJet H a x (n + 1) := by
  funext p
  have hl := hasDerivAt_spatial (centeredMovieJet_contDiff hH a x n) p.1 p.2
  have hi : HasDerivAt (fun s : ℝ => x.2 0 + s) 1 p.2 := by
    simpa only [Pi.add_apply, id_eq, zero_add] using!
      (hasDerivAt_const p.2 (x.2 0)).add (hasDerivAt_id p.2)
  have hr := (PlanarMovieJets.planeJet_hasDerivAt hH n a (x.1 + p.1) (x.2 0 + p.2)).scomp
    (h := fun s : ℝ => x.2 0 + s) p.2 hi
  exact hl.unique (by simpa only [centeredMovieJet, Function.comp_def, one_smul] using! hr)

private def singletonConfig : (ℝ × ℝ) →L[ℝ] PlanarMovieJets.AngleConfig 1 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem singletonConfig_surjective : Surjective singletonConfig := by
  intro x
  refine ⟨(x.1, x.2 0), ?_⟩
  apply Prod.ext
  · rfl
  · funext i
    exact congrArg x.2 (Subsingleton.elim (0 : Fin 1) i)

/-- A regular RI zero in the proved generic planar movie satisfies the actual ordinary-cusp
hypotheses after translating the event point to (0,0). No normalization is an input. -/
theorem ordinaryCusp_of_goodTests_ri {H : PlanarMovieJets.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarMovieJets.Space) ∞ H)
    {a : PlanarMovieJets.Param} (h : GenericPlanarMovie.GoodTests H a)
    (x : PlanarMovieJets.AngleConfig 1) (hx : x ∈ GenericPlanarMovie.domain 1)
    (hz : GenericPlanarMovie.test GenericPlanarMovie.riTest H (a, x) = 0) :
    OrdinaryCusp (centeredPlanarMovie H a x) := by
  have h0 := partialS_centeredMovieJet hH a x 0
  have h1 := partialS_centeredMovieJet hH a x 1
  have h2 := partialS_centeredMovieJet hH a x 2
  apply ordinaryCusp_of_velocity_submersion (centeredMovieJet_contDiff hH a x 0)
  · rw [h0]
    have he : PlanarMovieJets.planeJet H 1 (a, (x.1, x.2 0)) = 0 := hz
    simpa only [centeredMovieJet, add_zero] using he
  · let f : PlanarMovieJets.AngleConfig 1 → Plane :=
      fun y => GenericPlanarMovie.test GenericPlanarMovie.riTest H (a, y)
    have hf : ContDiff ℝ ∞ f :=
      (GenericPlanarMovie.test_contDiff hH GenericPlanarMovie.riTest GenericPlanarMovie.riTest.contDiff).comp
        (contDiff_const.prodMk contDiff_id)
    have hs : Surjective (fderiv ℝ f x) := h.ri_regular x hx trivial hz
    have he : partialS (centeredPlanarMovie H a x) =
        (fun p : ℝ × ℝ => f (x + singletonConfig p)) := by
      rw [h0]
      rfl
    have hp : HasFDerivAt (fun p : ℝ × ℝ => x + singletonConfig p) singletonConfig 0 := by
      simpa only [Pi.add_apply, zero_add] using!
        (hasFDerivAt_const x (0 : ℝ × ℝ)).add singletonConfig.hasFDerivAt
    have hd := (hf.differentiable (by simp) (x + singletonConfig 0)).hasFDerivAt.comp (0 : ℝ × ℝ) hp
    have hd' : HasFDerivAt (fun p : ℝ × ℝ => f (x + singletonConfig p))
        ((fderiv ℝ f x).comp singletonConfig) ((0 : ℝ), (0 : ℝ)) := by
      simpa only [Function.comp_def, map_zero, add_zero] using! hd
    rw [he, hd'.fderiv]
    exact hs.comp singletonConfig_surjective
  · apply plane_pair_independent_of_det_ne_zero
    have hd := h.cusp_nondegenerate hH x hx hz
    simpa [secondSourceJet, thirdSourceJet, h0, h1, h2, centeredMovieJet,
      PlanarMovieJets.jets] using! hd

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspNormalization




