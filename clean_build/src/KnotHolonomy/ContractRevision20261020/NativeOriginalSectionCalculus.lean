import KnotHolonomy.ContractRevision20261020.NativeCartanTensoriality
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Smoothness and exact connection linearity for the ORIGINAL adjoint and
original rank-two bundle sections. These discharge the actual regularity
requirements when differentiating the native Cartan curvature family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem originalAdjointEnd_add_apply (q : ASDGeometry.Complement G)
    (a b : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (a + b) s =
      ASDAdjoint.AdjointFiber.toEnd _ a s + ASDAdjoint.AdjointFiber.toEnd _ b s := rfl

theorem originalAdjointEnd_sub_apply (q : ASDGeometry.Complement G)
    (a b : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (a - b) s =
      ASDAdjoint.AdjointFiber.toEnd _ a s - ASDAdjoint.AdjointFiber.toEnd _ b s := rfl

theorem originalAdjointEnd_smul_apply (q : ASDGeometry.Complement G)
    (r : ℝ) (a : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (r • a) s =
      r • ASDAdjoint.AdjointFiber.toEnd _ a s := by
  have h := congrArg (fun L : E.Fiber q →L[ℝ] E.Fiber q => L s)
    ((ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)).map_smul r a)
  convert h using 1 <;> rfl

theorem originalAdjointEnd_apply_smul (q : ASDGeometry.Complement G)
    (a : ASDAdjoint.Fiber E q) (r : ℝ) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ a (r • s) =
      r • ASDAdjoint.AdjointFiber.toEnd _ a s := by
  exact (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) a).map_smul r s

/-- A genuine smooth adjoint section acts smoothly on a genuine smooth
original section, through the original inclusion into the actual Hom bundle. -/
theorem originalAdjointEnd_section_smooth
    (T : ASDAdjoint.Section E) (hT : ASDAdjoint.SmoothSection E J T)
    (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
    ASDAdjoint.SmoothOriginalSection E
      (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  have hEnd : ContMDiff (𝓡 4)
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model)) ∞
      (fun q => (⟨q, (ASDAdjoint.AdjointFiber.toEnd _ (T q)).restrictScalars ℝ⟩ :
        TotalSpace (ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model)
          (fun q => E.Fiber q →L[ℝ] E.Fiber q))) :=
    J.inclusion_smooth.comp hT
  exact hEnd.clm_bundle_apply hs

/-- An original smooth adjoint one-form contracted with an actual smooth
vector field is an original smooth adjoint section. -/
theorem originalOneForm_contraction_smooth
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (X : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) :
    ASDAdjoint.SmoothSection E J (fun q => oneFormLinear a q (X q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
    (fun q => (⟨q, oneFormLinear a q (X q)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
  simpa only [oneFormLinear_apply] using
    smoothTensor_contraction_contMDiff ASDAdjoint.AdjointModel a ha
      (fun _ : Fin 1 => X) (fun _ => hX)

/-- The original smooth reference connection differentiates an original
smooth section to a smooth Hom section, then contracts with the same field. -/
theorem originalCovariantContraction_smooth
    (A : E.SmoothConnection) (s : ASDAdjoint.OriginalSection E)
    (hs : ASDAdjoint.SmoothOriginalSection E s)
    (X : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) :
    ASDAdjoint.SmoothOriginalSection E (fun q => A.val s q (X q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace ASDSectors.SU2Model E.Fiber)) := hs
  have hA := A.property.contMDiff.contMDiff (σ := s)
    (by simpa using hs'.contMDiffOn)
  have hA' := contMDiffOn_univ.mp hA
  exact hA'.clm_bundle_apply hX

theorem originalConnection_add_apply (A : E.NativeConnection)
    (s t : ASDAdjoint.OriginalSection E)
    (hs : ASDAdjoint.SmoothOriginalSection E s)
    (ht : ASDAdjoint.SmoothOriginalSection E t)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    A (fun p => s p + t p) q v = A s q v + A t q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := A.isCovariantDerivativeOnUniv.add
    ((hs q).mdifferentiableAt (by simp)) ((ht q).mdifferentiableAt (by simp))
  convert congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) h using 1 <;> rfl

theorem originalConnection_smul_apply (A : E.NativeConnection)
    (r : ℝ) (s : ASDAdjoint.OriginalSection E)
    (hs : ASDAdjoint.SmoothOriginalSection E s)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    A (fun p => r • s p) q v = r • A s q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := A.isCovariantDerivativeOnUniv.smul_const r
    ((hs q).mdifferentiableAt (by simp))
  convert congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) h using 1 <;> rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
