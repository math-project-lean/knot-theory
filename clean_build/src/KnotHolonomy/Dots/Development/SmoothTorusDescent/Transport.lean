import KnotHolonomy.Dots.Development.SmoothTorusDescent.SmoothForm

/-!
# The descended smooth form and the existing transport

The tangent to a projected plane path is computed with the actual manifold
derivative. The frozen parallel transport then solves the one-form ODE on that
actual torus path. The winding-retaining CP002 arrow and deck holonomy are reused.
This does not assert an exterior extension or a preferred-longitude identification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport

/-- The actual derivative of smooth periodic gauge descent pulls back to the
actual plane derivative, with the tangent-space conversion displayed. -/
theorem gaugeOnTorus_mvfderiv_pullback {n : WithTop ℕ∞} (hn : 1 ≤ n) (hn' : n ≤ ∞)
    (g : PeriodicGauge) (hg : ContDiff ℝ n (fun p : Plane => (g.val p : Matrix2))) (p : Plane) :
    (mvfderiv torusModel (fun q : TorusSource => (gaugeOnTorus g q : Matrix2))
      (planeToTorus p)).comp (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p) =
      (fderiv ℝ (fun r : Plane => (g.val r : Matrix2)) p).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  have hchain := mvfderiv_comp p
    ((gaugeOnTorus_matrix_contMDiff_of_le hn' g hg (planeToTorus p)).mdifferentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn)))
    ((planeToTorus_contMDiff p).mdifferentiableAt (by simp))
  rw [← hchain]
  have he : (fun q : TorusSource => (gaugeOnTorus g q : Matrix2)) ∘ planeToTorus =
      (fun r : Plane => (g.val r : Matrix2)) := by
    funext r
    exact congrArg (fun u : SU2 => (u : Matrix2)) (gaugeOnTorus_plane g r)
  rw [he, mvfderiv_eq_fderiv]

/-- An ordinary plane vector gives an actual tangent vector on the fixed torus
only after the displayed canonical conversion and manifold derivative. -/
def liftedTangent (p w : Plane) : TangentSpace torusModel (planeToTorus p) :=
  mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w)

/-- The actual global torus one-form agrees with the frozen connection on lifted tangents. -/
theorem torusConnection_liftedTangent (omega v : ℝ) (p w : Plane) :
    torusConnection omega v (planeToTorus p) (liftedTangent p w) =
      constantConnection omega v w := by
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w))
    (torusConnection_pullback omega v p)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, liftedTangent] using h

/-- The tangent to an actual projected path is the pushforward of its actual plane derivative. -/
theorem projectedPath_tangent (γ : ℝ → Plane) {dγ : Plane} {t : ℝ}
    (hγ : HasDerivAt γ dγ t) :
    mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = liftedTangent (γ t) dγ := by
  rw [mfderiv_comp t
    ((planeToTorus_contMDiff (γ t)).mdifferentiableAt (by simp))
    hγ.differentiableAt.mdifferentiableAt]
  rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
  simp [liftedTangent, ContinuousLinearMap.comp_apply]

/-- The existing normalized transport solves the actual tangent-dependent torus ODE
along every supplied differentiable plane path and its actual projection. -/
theorem normalizedTransport_torus_parallel_equation (omega v : ℝ) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s : ℝ => (normalizedTransport omega v (γ t₀) (γ s) : Matrix2)) t +
      torusConnection omega v (planeToTorus (γ t))
        (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
        (normalizedTransport omega v (γ t₀) (γ t) : Matrix2) = 0 := by
  rw [projectedPath_tangent γ (hγ t).hasDerivAt, torusConnection_liftedTangent]
  exact normalizedTransport_path_parallel_equation omega v γ hγ t₀ t

/-- Actual uniqueness for the torus one-form ODE along projected differentiable paths,
proved by the frozen uniqueness theorem after the established tangent pullback. -/
theorem normalizedTransport_torus_unique_solution (omega v : ℝ) (γ : ℝ → Plane)
    (U : ℝ → Matrix2) (hγ : Differentiable ℝ γ) (hU : Differentiable ℝ U)
    (hODE : ∀ t : ℝ, deriv U t +
      torusConnection omega v (planeToTorus (γ t))
        (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) * U t = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    U t = (normalizedTransport omega v (γ t₀) (γ t) : Matrix2) := by
  apply normalizedTransport_unique_solution omega v γ U hγ hU _ t₀ hinit t
  intro s
  have hs := hODE s
  rw [projectedPath_tangent γ (hγ s).hasDerivAt, torusConnection_liftedTangent] at hs
  exact hs

/-- The same actual one-form ODE holds for the existing winding-retaining descended arrow. -/
theorem descendedTransport_torus_parallel_equation (omega v : ℝ) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s : ℝ => (descendedTransport omega v (pathArrow γ t₀ s) : Matrix2)) t +
      torusConnection omega v (planeToTorus (γ t))
        (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
        (descendedTransport omega v (pathArrow γ t₀ t) : Matrix2) = 0 :=
  normalizedTransport_torus_parallel_equation omega v γ hγ t₀ t

/-- The same transport attached to this smooth one-form retains the original deck holonomy. -/
theorem smoothTorusTransport_deck_holonomy (omega v : ℝ) (p : Plane) (k : ℤ × ℤ) :
    descendedTransport omega v (liftedArrow p (p + deckEmbedding k)) =
      deckHolonomy omega v (Multiplicative.ofAdd k) :=
  descendedTransport_deck_loop omega v p k


/-- A genuine smooth lifted deck path, parametrized on the real line. -/
def deckLine (p : Plane) (k : ℤ × ℤ) (t : ℝ) : Plane := p + t • deckEmbedding k

theorem deckLine_contDiff (p : Plane) (k : ℤ × ℤ) : ContDiff ℝ ∞ (deckLine p k) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

@[simp] theorem deckLine_zero (p : Plane) (k : ℤ × ℤ) : deckLine p k 0 = p := by
  simp [deckLine]

@[simp] theorem deckLine_one (p : Plane) (k : ℤ × ℤ) :
    deckLine p k 1 = p + deckEmbedding k := by simp [deckLine]

/-- The actual projected deck path is smooth on the fixed torus. -/
theorem projectedDeckLine_contMDiff (p : Plane) (k : ℤ × ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (planeToTorus ∘ deckLine p k) :=
  planeToTorus_contMDiff.comp (deckLine_contDiff p k).contMDiff

/-- Its endpoints agree in the actual torus, retaining both winding coordinates. -/
theorem projectedDeckLine_isLoop (p : Plane) (k : ℤ × ℤ) :
    planeToTorus (deckLine p k 1) = planeToTorus (deckLine p k 0) := by
  rw [deckLine_zero, deckLine_one, planeToTorus_deck]

/-- A concrete initial-normalized solution of the actual torus one-form ODE
around each smooth deck loop, with the original holonomy as its endpoint. -/
theorem deckLine_parallel_solution (omega v : ℝ) (p : Plane) (k : ℤ × ℤ) :
    (normalizedTransport omega v p (deckLine p k 0) = 1) ∧
    (∀ t : ℝ,
      deriv (fun s : ℝ => (normalizedTransport omega v p (deckLine p k s) : Matrix2)) t +
        torusConnection omega v (planeToTorus (deckLine p k t))
          (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ deckLine p k) t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
          (normalizedTransport omega v p (deckLine p k t) : Matrix2) = 0) ∧
    normalizedTransport omega v p (deckLine p k 1) =
      deckHolonomy omega v (Multiplicative.ofAdd k) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    simpa only [deckLine_zero] using normalizedTransport_torus_parallel_equation omega v
      (deckLine p k) ((deckLine_contDiff p k).differentiable (by simp)) 0 t
  · simpa only [deckLine_one, descendedTransport_liftedArrow] using descendedTransport_deck_loop omega v p k

end KnotHolonomy.Dots.Development.SmoothTorusDescent
