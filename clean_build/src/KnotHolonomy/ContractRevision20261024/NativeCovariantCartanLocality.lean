import KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth

/-!
Native Cartan expressions are unchanged by actual smooth germ replacements.
This permits use of global smooth bump extensions while keeping the original
FiberBundle.extend sections and vector fields in the final curvature scalar.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCovariantCartanLocality
open NativeCovariantAlongSmooth

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

theorem extend_eventually_mdifferentiable [ContMDiffVectorBundle ∞ F V I]
    {x : M} (v : V x) :
    ∀ᶠ q in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (FiberBundle.extend F v)) q := by
  obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F v
  filter_upwards [hU, eventually_eventually_nhds.2 hU] with q hq hUq
  exact ((hs q hq).contMDiffAt hUq).mdifferentiableAt (by simp)

theorem covariantAlong_eventuallyEq (b : CovariantDerivative I F V)
    {x : M} {s t : ∀ p, V p}
    (hs : ∀ᶠ q in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) q)
    (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t)) (hst : ∀ᶠ q in 𝓝 x, s q = t q)
    {X Y : ∀ p : M, TangentSpace I p} (hXY : ∀ᶠ q in 𝓝 x, X q = Y q) :
    ∀ᶠ q in 𝓝 x, b s q (X q) = b t q (Y q) := by
  filter_upwards [hs, hst.eventually_nhds, hXY] with q hsq hstq hq
  have hb : b s q = b t q := b.isCovariantDerivativeOn.congr_of_eventuallyEq
    hsq ((ht q).mdifferentiableAt (by simp)) (s := Set.univ) (by simp) hstq
  rw [hb, hq]

def cartan (b : CovariantDerivative I F V)
    (X Y : ∀ p : M, TangentSpace I p) (s : ∀ p, V p) (x : M) : V x :=
  b (fun q => b s q (Y q)) x (X x) - b (fun q => b s q (X q)) x (Y x) -
    b s x (_root_.VectorField.mlieBracket I X Y x)

theorem cartan_eq_smooth_replacement (b : CovariantDerivative I F V)
    [b.ContMDiffCovariantDerivative ∞] {x : M} {s t : ∀ p, V p}
    (hs : ∀ᶠ q in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% s) q)
    (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t)) (hst : ∀ᶠ q in 𝓝 x, s q = t q)
    {X Y X' Y' : ∀ p : M, TangentSpace I p}
    (hX' : ContMDiff I I.tangent ∞ (T% X'))
    (hY' : ContMDiff I I.tangent ∞ (T% Y'))
    (hX : ∀ᶠ q in 𝓝 x, X q = X' q) (hY : ∀ᶠ q in 𝓝 x, Y q = Y' q) :
    cartan I b X Y s x = cartan I b X' Y' t x := by
  have hcx := covariantAlong_eventuallyEq I b hs ht hst hX
  have hcy := covariantAlong_eventuallyEq I b hs ht hst hY
  have hsx := covariantAlong_smooth I b ht hX'
  have hsy := covariantAlong_smooth I b ht hY'
  have hmx := (hsx x).mdifferentiableAt (by simp)
  have hmy := (hsy x).mdifferentiableAt (by simp)
  have hmxold : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (fun q => b s q (X q))) x :=
    hmx.congr_of_eventuallyEq (hcx.mono fun q hq => congrArg
      (fun v : V q => (⟨q, v⟩ : TotalSpace F V)) hq)
  have hmyold : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (fun q => b s q (Y q))) x :=
    hmy.congr_of_eventuallyEq (hcy.mono fun q hq => congrArg
      (fun v : V q => (⟨q, v⟩ : TotalSpace F V)) hq)
  have hbx := b.isCovariantDerivativeOn.congr_of_eventuallyEq
    hmxold hmx (s := Set.univ) (by simp) hcx
  have hby := b.isCovariantDerivativeOn.congr_of_eventuallyEq
    hmyold hmy (s := Set.univ) (by simp) hcy
  have hbs := b.isCovariantDerivativeOn.congr_of_eventuallyEq
    hs.self_of_nhds ((ht x).mdifferentiableAt (by simp)) (s := Set.univ) (by simp) hst
  have hbr := (Filter.EventuallyEq.mlieBracket_vectorField (I := I) hX hY).self_of_nhds
  simp only [cartan, hbx, hby, hbs, hX.self_of_nhds, hY.self_of_nhds, hbr]

end KnotHolonomy.ContractRevision20261024.NativeCovariantCartanLocality
