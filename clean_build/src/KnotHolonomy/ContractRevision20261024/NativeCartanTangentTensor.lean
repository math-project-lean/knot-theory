import KnotHolonomy.ContractRevision20261024.NativeCovariantCartanLocality
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
The genuine native Cartan expression on a smooth section is a continuous
alternating bilinear function of the two tangent values.  The connection
and its section are unchanged.  The proof applies Mathlib's tensoriality
criterion directly to the native Leibniz and Lie bracket formulas.

The tensoriality algebra was compared with the original NativeExterior
source. No historical NativeSmoothD1 or exterior-regularity artifact is
used as a new qualification authority or as a mathematical input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Filter FiberBundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCartanTangentTensor
open NativeCovariantAlongSmooth NativeCovariantCartanLocality

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (b : CovariantDerivative I F V) [b.ContMDiffCovariantDerivative ∞]
  {s : ∀ p, V p} (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% s))

include hs

local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
local instance : IsManifold I (minSmoothness ℝ 2) M :=
  IsManifold.of_le (n := ∞) (by simp)

omit [CompleteSpace E] in
theorem covariant_section_smooth :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p => (⟨p, b s p⟩ : TotalSpace (E →L[ℝ] F)
        (fun q => TangentSpace I q →L[ℝ] V q))) := by
  let : ContMDiffCovariantDerivativeOn F ∞ (↑b) Set.univ :=
    CovariantDerivative.ContMDiffCovariantDerivative.contMDiff
  apply contMDiffOn_univ.mp
  exact ContMDiffCovariantDerivativeOn.contMDiff (by simpa using hs.contMDiffOn)

omit [CompleteSpace E] in
theorem covariant_tangent_evaluation_smooth :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TangentBundle I M => (⟨z.proj, b s z.proj z.2⟩ : TotalSpace F V)) := by
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  exact ((covariant_section_smooth I b hs).comp hp).clm_bundle_apply contMDiff_id

omit [CompleteSpace E] in
theorem covariantAlong_mdifferentiableAt {X : ∀ p : M, TangentSpace I p} {p : M}
    (hX : MDifferentiableAt I I.tangent (T% X) p) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (fun q => b s q (X q))) p :=
  ((covariant_tangent_evaluation_smooth I b hs).mdifferentiable (by simp) _).comp p hX

private theorem cartan_tensorial_left (p : M) (Y : ∀ q : M, TangentSpace I q) :
    TensorialAt I E (fun X => cartan I b X Y s p) p where
  smul hf hX := by
    rename_i f X
    have h := covariantAlong_mdifferentiableAt I b hs hX
    have he : (fun q => b s q ((f • X) q)) = f • (fun q => b s q (X q)) := by
      funext q
      exact (b s q).map_smul (f q) (X q)
    unfold cartan
    rw [he, b.isCovariantDerivativeOnUniv.leibniz h hf]
    simp [VectorField.mlieBracket_smul_left hf hX]
    module
  add hX hX' := by
    rename_i X X'
    have h := covariantAlong_mdifferentiableAt I b hs hX
    have h' := covariantAlong_mdifferentiableAt I b hs hX'
    have he : (fun q => b s q ((X + X') q)) =
        (fun q => b s q (X q)) + (fun q => b s q (X' q)) := by
      funext q
      exact (b s q).map_add (X q) (X' q)
    unfold cartan
    rw [he, b.isCovariantDerivativeOnUniv.add h h']
    simp only [Pi.add_apply, add_apply, VectorField.mlieBracket_add_left hX hX', map_add]
    abel

private theorem cartan_tensorial_right (p : M) (X : ∀ q : M, TangentSpace I q) :
    TensorialAt I E (fun Y => cartan I b X Y s p) p where
  smul hf hY := by
    rename_i f Y
    have h := covariantAlong_mdifferentiableAt I b hs hY
    have he : (fun q => b s q ((f • Y) q)) = f • (fun q => b s q (Y q)) := by
      funext q
      exact (b s q).map_smul (f q) (Y q)
    unfold cartan
    rw [he, b.isCovariantDerivativeOnUniv.leibniz h hf]
    simp [VectorField.mlieBracket_smul_right hf hY]
    module
  add hY hY' := by
    rename_i Y Y'
    have h := covariantAlong_mdifferentiableAt I b hs hY
    have h' := covariantAlong_mdifferentiableAt I b hs hY'
    have he : (fun q => b s q ((Y + Y') q)) =
        (fun q => b s q (Y q)) + (fun q => b s q (Y' q)) := by
      funext q
      exact (b s q).map_add (Y q) (Y' q)
    unfold cartan
    rw [he, b.isCovariantDerivativeOnUniv.add h h']
    simp only [Pi.add_apply, add_apply, VectorField.mlieBracket_add_right hY hY', map_add]
    abel

variable [FiniteDimensional ℝ E]

def cartanTensor (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] V p :=
  TensorialAt.mkHom₂ (fun X Y => cartan I b X Y s p) p
    (fun Y _ => cartan_tensorial_left I b hs p Y)
    (fun X _ => cartan_tensorial_right I b hs p X)

theorem cartanTensor_apply {p : M} {X Y : ∀ q : M, TangentSpace I q}
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p) :
    cartanTensor I b hs p (X p) (Y p) = cartan I b X Y s p :=
  TensorialAt.mkHom₂_apply _ _ hX hY

theorem cartanTensor_apply_extend (p : M) (u v : TangentSpace I p) :
    cartanTensor I b hs p u v = cartan I b (extend E u) (extend E v) s p := by
  simp only [cartanTensor, TensorialAt.mkHom₂_apply_eq_extend]

theorem cartanTensor_self (p : M) (v : TangentSpace I p) :
    cartanTensor I b hs p v v = 0 := by
  simp [cartanTensor_apply_extend, cartan]

theorem cartanTensor_antisymm (p : M) (u v : TangentSpace I p) :
    cartanTensor I b hs p u v = -cartanTensor I b hs p v u := by
  simp only [cartanTensor_apply_extend, cartan]
  rw [VectorField.mlieBracket_swap]
  simp only [Pi.neg_apply, map_neg]
  abel

theorem cartanTensor_evaluation_smooth (X Y : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun p => cartanTensor I b hs p (X p) (Y p))) := by
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hbr : ContMDiff I I.tangent ∞ (T% (VectorField.mlieBracket I X Y)) := by
    intro p
    exact (hX p).mlieBracket_vectorField (hY p) (by simp)
  have h1 := covariantAlong_smooth I b (covariantAlong_smooth I b hs hY) hX
  have h2 := covariantAlong_smooth I b (covariantAlong_smooth I b hs hX) hY
  have h3 := covariantAlong_smooth I b hs hbr
  convert (h1.sub_section h2).sub_section h3 using 1
  funext p
  congr 1
  exact cartanTensor_apply I b hs ((hX p).mdifferentiableAt (by simp))
    ((hY p).mdifferentiableAt (by simp))

end KnotHolonomy.ContractRevision20261024.NativeCartanTangentTensor
