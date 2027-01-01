import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeKoszul
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Naturality of the literal original Levi-Civita formula under an
actual local metric isometry. The proof uses the original Koszul identity,
the actual manifold chain rule, and Mathlib's genuine pullback bracket.
This intermediate theorem is consumed by the same normal covering map;
its metric and invertibility premises are proved there from the original
cone metric, rather than supplied as new contract assumptions. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold (𝓡 n) ∞ N]
  (g : SmoothMetric (n := n) M) (h : SmoothMetric (n := n) N) (f : M → N) (x : M)

theorem nativePullbackMetric_pair
    (hi : (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (hmetric : ∀ v w, g.tensor x v w = h.tensor (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (X Y : VectorField (n := n) (M := N)) :
    g.tensor x (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X x)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y x) = h.tensor (f x) (X (f x)) (Y (f x)) := by
  rw [hmetric]
  simp only [_root_.VectorField.mpullback_apply,hi.self_apply_inverse]

theorem nativePullbackMetric_pair_germ
    (hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, g.tensor y v w = h.tensor (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (X Y : VectorField (n := n) (M := N)) :
    (fun y => g.tensor y (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y y)) =ᶠ[𝓝 x]
        (fun y => h.tensor (f y) (X (f y)) (Y (f y))) := by
  filter_upwards [hi,hmetric] with y hy hm
  exact nativePullbackMetric_pair g h f y hy hm X Y

theorem nativePullbackMetric_directional
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, g.tensor y v w = h.tensor (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (X Y Z : VectorField (n := n) (M := N))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Z y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x)) :
    mvfderiv (𝓡 n) (fun y => g.tensor y
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Z y)) x
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X x) =
    mvfderiv (𝓡 n) (fun y => h.tensor y (Y y) (Z y)) (f x) (X (f x)) := by
  have he := nativePullbackMetric_pair_germ g h f x hi hmetric Y Z
  have hd : mvfderiv (𝓡 n) (fun y => g.tensor y
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Z y)) x =
      mvfderiv (𝓡 n) ((fun y => h.tensor y (Y y) (Z y)) ∘ f) x := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L => L v) (he.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ,ℝ)))
  have hphi := (nativeMetricPair_contMDiffAt h Y Z (f x) hY hZ).mdifferentiableAt (by simp)
  rw [hd,mvfderiv_comp_apply x hphi (hf.mdifferentiableAt (by simp))]
  simp only [_root_.VectorField.mpullback_apply,hi.self_of_nhds.self_apply_inverse]

theorem nativePullbackMetric_bracket_pair
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hi : (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (hmetric : ∀ v w, g.tensor x v w = h.tensor (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (X Y Z : VectorField (n := n) (M := N))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,X y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x)) :
    g.tensor x (_root_.VectorField.mlieBracket (𝓡 n)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y) x)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Z x) =
    h.tensor (f x) (_root_.VectorField.mlieBracket (𝓡 n) X Y (f x)) (Z (f x)) := by
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  rw [← _root_.VectorField.mpullback_mlieBracket
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hf (by simp)]
  exact nativePullbackMetric_pair g h f x hi hmetric _ Z

theorem nativePullbackMetric_koszul
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, g.tensor y v w = h.tensor (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (X Y Z : VectorField (n := n) (M := N))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,X y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Z y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x)) :
    nativeKoszulScalar g (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Z) x = nativeKoszulScalar h X Y Z (f x) := by
  unfold nativeKoszulScalar
  rw [nativePullbackMetric_directional g h f x hf hi hmetric X Y Z hY hZ,
    nativePullbackMetric_directional g h f x hf hi hmetric Y X Z hX hZ,
    nativePullbackMetric_directional g h f x hf hi hmetric Z X Y hX hY,
    nativePullbackMetric_bracket_pair g h f x hf hi.self_of_nhds hmetric.self_of_nhds X Y Z hX hY,
    nativePullbackMetric_bracket_pair g h f x hf hi.self_of_nhds hmetric.self_of_nhds Y Z X hY hZ,
    nativePullbackMetric_bracket_pair g h f x hf hi.self_of_nhds hmetric.self_of_nhds Z X Y hZ hX]

theorem nativeLeviCivita_mpullback_pairing
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, g.tensor y v w = h.tensor (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (X Y Z : VectorField (n := n) (M := N))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,X y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Z y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x)) :
    h.tensor (f x) (mfderiv (𝓡 n) (𝓡 n) f x (leviCivitaFormula g
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X) x)) (Z (f x)) =
    h.tensor (f x) (leviCivitaFormula h Y X (f x)) (Z (f x)) := by
  have hXp := hX.mpullback_vectorField_preimage hf hi.self_of_nhds (by simp)
  have hYp := hY.mpullback_vectorField_preimage hf hi.self_of_nhds (by simp)
  have hZp := hZ.mpullback_vectorField_preimage hf hi.self_of_nhds (by simp)
  have hgK := nativeLeviCivita_koszul g x _ _ _ hXp hYp hZp
  have hhK := nativeLeviCivita_koszul h (f x) X Y Z hX hY hZ
  rw [nativePullbackMetric_koszul g h f x hf hi hmetric X Y Z hX hY hZ] at hgK
  rw [hmetric.self_of_nhds] at hgK
  simp only [_root_.VectorField.mpullback_apply,hi.self_of_nhds.self_apply_inverse] at hgK
  linarith

/-- Equality of the actual tangent vectors follows by testing against
one native smooth extension of each tangent vector, then positivity of
the SAME physical metric. -/
theorem nativeLeviCivita_mpullback
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w, g.tensor y v w = h.tensor (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (X Y : VectorField (n := n) (M := N))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,X y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (f x)) :
    mfderiv (𝓡 n) (𝓡 n) f x (leviCivitaFormula g
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
      (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X) x) = leviCivitaFormula h Y X (f x) := by
  apply sub_eq_zero.mp
  by_contra hne
  let v := mfderiv (𝓡 n) (𝓡 n) f x (leviCivitaFormula g
    (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
    (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X) x) - leviCivitaFormula h Y X (f x)
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (Model n) (k := (∞ : ℕ∞ω)) v
  have hpair := nativeLeviCivita_mpullback_pairing g h f x hf hi hmetric
    X Y (FiberBundle.extend (Model n) v) hX hY hZ
  have hzero : h.tensor (f x) v v = 0 := by
    rw [FiberBundle.extend_apply_self] at hpair
    have hlin := congrArg (fun L : TangentSpace (𝓡 n) (f x) →L[ℝ] ℝ => L v)
      ((h.tensor (f x)).map_sub
        (mfderiv (𝓡 n) (𝓡 n) f x (leviCivitaFormula g
        (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
        (_root_.VectorField.mpullback (𝓡 n) (𝓡 n) f X) x))
        (leviCivitaFormula h Y X (f x)))
    exact hlin.trans (sub_eq_zero.mpr hpair)
  exact (h.positive (f x) v hne).ne' hzero

#print axioms nativePullbackMetric_koszul
#print axioms nativeLeviCivita_mpullback_pairing
#print axioms nativeLeviCivita_mpullback

end KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
