import KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature

universe u

private theorem directional_mdifferentiableAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (f : M → SU2Model) (X : ∀ p : M, TangentSpace (𝓡 4) p) (q : M)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f q)
    (hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) M)) q) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (fun p => mvfderiv (𝓡 4) f p (X p)) q := by
  have hf₂ : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) 2 f q := hf.of_le (by simp)
  obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hf₂
  obtain ⟨U, hUs, hU, hq⟩ := mem_nhds_iff.mp hs
  have ht := (hfs.mono hUs).contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hU.uniqueMDiffOn
  have hv := (contMDiff_snd_tangentBundle_modelSpace SU2Model 𝓘(ℝ, SU2Model)
    (n := 1)).comp_contMDiffOn ht
  have he : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, SU2Model) 1
      (fun z : TangentBundle (𝓡 4) M => mvfderiv (𝓡 4) f z.proj z.2)
      ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U) := by
    apply hv.congr
    intro z hz
    change (mfderiv (𝓡 4) 𝓘(ℝ, SU2Model) f z.proj) z.2 =
      (mfderivWithin (𝓡 4) 𝓘(ℝ, SU2Model) f U z.proj) z.2
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]
  have hX₁ := (hX.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffWithinAt (s := U)
  exact ((he _ (show (⟨q, X q⟩ : TangentBundle (𝓡 4) M) ∈
    (π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U from hq)).comp q hX₁
    (fun _ hp => hp)).contMDiffAt (hU.mem_nhds hq) |>.mdifferentiableAt one_ne_zero

theorem ambient_diagonal_derivative_has_its_actual_scalar_curvature :
∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (J : SU2Model →L[ℝ] SU2Model)
    (b : ∀ p : M, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    let D := fun (f : M → SU2Model) (X : ∀ p : M, TangentSpace (𝓡 4) p) (p : M) =>
      mvfderiv (𝓡 4) f p (X p) + b p (X p) • J (f p)
    ∀ (X Y : ∀ p : M, TangentSpace (𝓡 4) p) (q : M) (f : M → SU2Model),
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) M)) q →
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) M)) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (Y p)) q →
    D (D f Y) X q - D (D f X) Y q - D f (_root_.VectorField.mlieBracket (𝓡 4) X Y) q =
      (mvfderiv (𝓡 4) (fun p => b p (Y p)) q (X q) -
       mvfderiv (𝓡 4) (fun p => b p (X p)) q (Y q) -
       b q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • J (f q) := by
  intro M _ _ _ J b D X Y q f hX hY hf hbx hby
  have hdf := hf.mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt 𝓘(ℝ, SU2Model) 𝓘(ℝ, SU2Model) J (f q) :=
    J.differentiableAt.mdifferentiableAt
  have hJf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (fun p => J (f p)) q :=
    hJ.comp q hdf
  have hc : mvfderiv (𝓡 4) (fun p => J (f p)) q = J.comp (mvfderiv (𝓡 4) f q) := by
    change mvfderiv (𝓡 4) (J ∘ f) q = _
    rw [mvfderiv_comp q hJ hdf, mvfderiv_eq_fderiv, J.fderiv]
    rfl
  have hd (V : ∀ p : M, TangentSpace (𝓡 4) p)
      (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, V p⟩ : TangentBundle (𝓡 4) M)) q)
      (hb : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (V p)) q)
      (w : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) (D f V) q w =
        mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) f p (V p)) q w +
        (b q (V q) • J (mvfderiv (𝓡 4) f q w) +
         mvfderiv (𝓡 4) (fun p => b p (V p)) q w • J (f q)) := by
    have hv := directional_mdifferentiableAt f V q hf hV
    have ha := hb.mdifferentiableAt (by simp)
    change mvfderiv (𝓡 4) ((fun p => mvfderiv (𝓡 4) f p (V p)) +
      (fun p => b p (V p)) • (fun p => J (f p))) q w = _
    rw [mvfderiv_add hv (ha.smul hJf), mvfderiv_smul ha hJf, hc]
    rfl
  have hcomm := ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket f X Y q hf hX hY
  change mvfderiv (𝓡 4) (D f Y) q (X q) + b q (X q) • J (D f Y q) -
      (mvfderiv (𝓡 4) (D f X) q (Y q) + b q (Y q) • J (D f X q)) -
      D f (_root_.VectorField.mlieBracket (𝓡 4) X Y) q = _
  rw [hd Y hY hby, hd X hX hbx]
  dsimp only [D]
  rw [hcomm]
  simp only [map_add, map_smul, smul_add, sub_smul, smul_smul]
  rw [mul_comm (b q (X q)) (b q (Y q))]
  abel

private theorem checkedExpected :
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (J : SU2Model →L[ℝ] SU2Model)
    (b : ∀ p : M, TangentSpace (𝓡 4) p →L[ℝ] ℝ),
    let D := fun (f : M → SU2Model) (X : ∀ p : M, TangentSpace (𝓡 4) p) (p : M) =>
      mvfderiv (𝓡 4) f p (X p) + b p (X p) • J (f p)
    ∀ (X Y : ∀ p : M, TangentSpace (𝓡 4) p) (q : M) (f : M → SU2Model),
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) M)) q →
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) M)) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (Y p)) q →
    D (D f Y) X q - D (D f X) Y q - D f (_root_.VectorField.mlieBracket (𝓡 4) X Y) q =
      (mvfderiv (𝓡 4) (fun p => b p (Y p)) q (X q) -
       mvfderiv (𝓡 4) (fun p => b p (X p)) q (Y q) -
       b q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • J (f q) := ambient_diagonal_derivative_has_its_actual_scalar_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature
