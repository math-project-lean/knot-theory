import KnotHolonomy.ContractRevision20261024.NativeComplexDualConnection

/-!
The constructed native complex-dual connection differentiates the actual
evaluation pairing against the unchanged original connection.  The only
compatibility input is the original global complex Leibniz clause; all
local coefficient and smooth-extension inputs are supplied internally.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualEvaluation
open NativeCovariantLocalization NativeComplexGlobalFrame
open NativeComplexConnectionLocality NativeComplexHomEvaluation NativeComplexDualConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Genuine real-base differentiation of complex multiplication. -/
theorem complex_mvfderiv_mul {f g : M → ℂ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g p) :
    mvfderiv I (f * g) p = f p • mvfderiv I g p + g p • mvfderiv I f p :=
  (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I]

/-- Evaluation differentiation for the actual constructed dual connection,
with the SAME original connection b in the second summand. -/
theorem dualConnection_evaluation (b : CovariantDerivative I ℂ V)
    (hC : GlobalComplexLeibniz I b)
    (f : ∀ p, V p →L[ℂ] ℂ) (s : ∀ p, V p)
    (hf : ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) ∞
      (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun r => V r →L[ℂ] ℂ))))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% s))
    (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => f q (s q)) p v =
      dualConnection I b f p v (s p) + f p (b s p v) := by
  let e := trivializationAt ℂ V p
  let c := localCoefficient (V := V) p s
  let t := smoothFrame I (V := V) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ V p
  have hc : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ c e.baseSet := localCoefficient_smooth I p hs
  have ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (T% t) := smoothFrame_contMDiff I p
  have hct := complex_smul_contMDiffOn I hc (ht.contMDiffOn (s := e.baseSet))
  have hrep : ∀ᶠ q in 𝓝 p, s q = c q • t q := smoothFrame_representation_germ I p s
  have hb : b s p = b (fun q => c q • t q) p :=
    b.isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hs p).mdifferentiableAt (by simp))
      ((hct.contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt (by simp))
      (s := Set.univ) (by simp) hrep
  have hbs : b s p v = c p • b t p v + mvfderiv I c p v • t p := by
    rw [hb]
    exact complexLeibniz_on_open I b hC e.open_baseSet hc ht.contMDiffOn hp v
  have hft : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun q => f q (t q)) := contMDiff_eval I hf ht
  have hpair : (fun q => f q (s q)) =ᶠ[𝓝 p] (fun q => c q * f q (t q)) := by
    filter_upwards [hrep] with q hq
    rw [hq, map_smul]
    rfl
  have hd : mvfderiv I (fun q => f q (s q)) p =
      mvfderiv I (c * (fun q => f q (t q))) p :=
    hpair.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℂ))
  have hcp : c p = lineCoordinates (V := V) p (s p) := by
    change e.continuousLinearMapAt ℂ p (s p) =
      VectorBundle.continuousLinearEquivAt ℂ ℂ V p (s p)
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hp,
      VectorBundle.continuousLinearEquivAt_apply ℂ ℂ V p]
  rw [hd, complex_mvfderiv_mul I
    ((hc.contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hft p).mdifferentiableAt (by simp)), dualConnection_apply, hbs,
    map_add, map_smul, map_smul, ← hcp]
  change c p * mvfderiv I (fun q => f q (t q)) p v +
      f p (t p) * mvfderiv I c p v =
    (mvfderiv I (fun q => f q (t q)) p v - f p (b t p v)) * c p +
      (c p * f p (b t p v) + mvfderiv I c p v * f p (t p))
  ring

end KnotHolonomy.ContractRevision20261024.NativeComplexDualEvaluation
