import P026OrdinaryActualFrame
import P026RecoveryBasis

/-! The literal native derivative in the same section-built frame, proved
by finite-basis expansion and the native covariant derivative Leibniz law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG32Recovery

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
  (σ : ∀ q, E.AmbientFiber q) (hσ : ASDReference.SmoothAmbientSection E σ)

def originalFrameSectionLinear : AdjointModel →ₗ[ℝ] Section E where
  toFun := originalFrameSection E σ hσ
  map_add' := originalFrameSection_add E σ hσ
  map_smul' := originalFrameSection_smul E σ hσ

def originalFrameField (f : ASDGeometry.Complement G → AdjointModel) : Section E :=
  fun p => originalFrameSection E σ hσ (f p) p

def originalFrameScalar (f : ASDGeometry.Complement G → AdjointModel) (i : Fin 3)
    (p : ASDGeometry.Complement G) : ℝ := nativeOrthonormalBasis.repr (f p) i

theorem originalFrameField_on (f : ASDGeometry.Complement G → AdjointModel)
    (q : originalSectionOpen E σ hσ) :
    originalFrameField E σ hσ f q.val = originalSectionAdjointFrame E σ hσ q (f q.val) :=
  originalFrameSection_on E σ hσ (f q.val) q

theorem originalFrameField_sum (f : ASDGeometry.Complement G → AdjointModel) :
    originalFrameField E σ hσ f =
      ∑ i : Fin 3, originalFrameScalar f i • originalFrameSection E σ hσ (nativeOrthonormalBasis i) := by
  funext p
  have h := congrArg (fun T => originalFrameSectionLinear E σ hσ T p)
    (nativeOrthonormalBasis.sum_repr (f p))
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    originalFrameField, originalFrameScalar, originalFrameSectionLinear,
    LinearMap.coe_mk, AddHom.coe_mk] using! h.symm

variable (J : ASDAdjoint.Geometry E)

omit J in
theorem originalFrameScalar_smoothAt (f : ASDGeometry.Complement G → AdjointModel)
    (q : ASDGeometry.Complement G) (i : Fin 3) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ f q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (originalFrameScalar f i) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hf
  let L : AdjointModel →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp nativeOrthonormalBasis.repr.toContinuousLinearMap
  exact L.contDiff.contMDiff.contMDiffAt.comp q hf

omit J in
theorem originalFrameScalar_mfderiv (f : ASDGeometry.Complement G → AdjointModel)
    (q : ASDGeometry.Complement G) (i : Fin 3) (w : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ f q →
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (originalFrameScalar f i) q w =
      nativeOrthonormalBasis.repr (mfderiv (𝓡 4) 𝓘(ℝ, AdjointModel) f q w) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hf
  let L : AdjointModel →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp nativeOrthonormalBasis.repr.toContinuousLinearMap
  have hL : HasMFDerivAt 𝓘(ℝ, AdjointModel) 𝓘(ℝ, ℝ) L (f q) L :=
    L.hasFDerivAt.hasMFDerivAt
  have hd := (hL.comp q (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun R : Model 4 →L[ℝ] ℝ => R w) hd

omit J in
theorem originalFrameScalar_mvfderiv (f : ASDGeometry.Complement G → AdjointModel)
    (q : ASDGeometry.Complement G) (i : Fin 3) (w : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ f q →
    mvfderiv (𝓡 4) (originalFrameScalar f i) q w =
      nativeOrthonormalBasis.repr (mvfderiv (𝓡 4) f q w) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact originalFrameScalar_mfderiv f q i w

theorem originalFrameField_contMDiffAt (f : ASDGeometry.Complement G → AdjointModel)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ f q.val →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, originalFrameField E σ hσ f p⟩ : TotalSpace AdjointModel (Fiber E))) q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hf
  rw [originalFrameField_sum E σ hσ f]
  simpa only [Finset.sum_apply] using! ContMDiffAt.sum_section (s := Finset.univ) (fun i _ =>
    (originalFrameScalar_smoothAt f q.val i hf).smul_section
      (originalFrameSection_contMDiffAt E σ hσ J (nativeOrthonormalBasis i) q))

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

theorem originalCovariant_sum {ι : Type*} (t : Finset ι)
    (T : ι → Section E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    (∀ i ∈ t, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T i p⟩ : TotalSpace AdjointModel (Fiber E))) q) →
    Dref.val (∑ i ∈ t, T i) q = ∑ i ∈ t, Dref.val (T i) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  classical
  induction t using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact Dref.val.isCovariantDerivativeOnUniv.zero
  | @insert i t hi ih =>
      intro hT
      have hiT := hT i (Finset.mem_insert_self i t)
      have htT := fun j hj => hT j (Finset.mem_insert_of_mem hj)
      have hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
          (fun p => (⟨p, (∑ j ∈ t, T j) p⟩ : TotalSpace AdjointModel (Fiber E))) q :=
        by simpa only [Finset.sum_apply] using! ContMDiffAt.sum_section (s := t) htT
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Dref.val.isCovariantDerivativeOnUniv.add
          (hiT.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), ih htT]

/-- Full local Leibniz expansion in the same section-built frame. The
coefficient is the original native derivative of its constant frame fields. -/
theorem originalFrameField_covariant (f : ASDGeometry.Complement G → AdjointModel)
    (q : originalSectionOpen E σ hσ) (w : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ f q.val →
    (originalSectionAdjointFrame E σ hσ q).symm
        (Dref.val (originalFrameField E σ hσ f) q.val w) =
      mvfderiv (𝓡 4) f q.val w +
        originalFrameConnection E σ hσ J Aref Dref q w (f q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hf
  let b := nativeOrthonormalBasis
  let g := originalFrameScalar f
  let T := fun i : Fin 3 => originalFrameSection E σ hσ (b i)
  let Φ := originalSectionAdjointFrame E σ hσ q
  let C := originalFrameConnection E σ hσ J Aref Dref q w
  have hg (i : Fin 3) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g i) q.val :=
    originalFrameScalar_smoothAt f q.val i hf
  have hT (i : Fin 3) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T i p⟩ : TotalSpace AdjointModel (Fiber E))) q.val :=
    originalFrameSection_contMDiffAt E σ hσ J (b i) q
  have hsumD := originalCovariant_sum E J Aref Dref Finset.univ
    (fun i : Fin 3 => g i • T i) q.val (fun i _ => (hg i).smul_section (hT i))
  have hterm (i : Fin 3) :
      Φ.symm (Dref.val (g i • T i) q.val w) =
        g i q.val • C (b i) + (mvfderiv (𝓡 4) (g i) q.val w) • b i := by
    have hd := Dref.val.isCovariantDerivativeOnUniv.leibniz
      ((hT i).mdifferentiableAt (by simp)) ((hg i).mdifferentiableAt (by simp))
    rw [hd]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, mvfderiv]
    have hread : Φ.symm (T i q.val) = b i := by
      change Φ.symm (originalFrameSection E σ hσ (b i) q.val) = _
      rw [originalFrameSection_on]
      exact Φ.symm_apply_apply (b i)
    rw [hread]
    rfl
  have hsum : Φ.symm (Dref.val (originalFrameField E σ hσ f) q.val w) =
      ∑ i : Fin 3, (g i q.val • C (b i) +
        (mvfderiv (𝓡 4) (g i) q.val w) • b i) := by
    rw [originalFrameField_sum E σ hσ f]
    change Φ.symm (Dref.val (∑ i : Fin 3, g i • T i) q.val w) = _
    rw [hsumD]
    simp only [sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hfirst : (∑ i : Fin 3, g i q.val • C (b i)) = C (f q.val) := by
    calc
      (∑ i : Fin 3, g i q.val • C (b i)) = C (∑ i : Fin 3, g i q.val • b i) := by
        simp only [map_sum, map_smul]
      _ = C (f q.val) := congrArg C (b.sum_repr (f q.val))
  have hsecond : (∑ i : Fin 3,
      (mvfderiv (𝓡 4) (g i) q.val w) • b i) =
      mvfderiv (𝓡 4) f q.val w := by
    change (∑ i : Fin 3,
      (mvfderiv (𝓡 4) (originalFrameScalar f i) q.val w) • b i) = _
    simp_rw [originalFrameScalar_mvfderiv f q.val _ w hf]
    exact b.sum_repr _
  rw [Finset.sum_add_distrib, hfirst, hsecond] at hsum
  exact hsum.trans (add_comm _ _)

#print axioms originalFrameField_contMDiffAt
#print axioms originalCovariant_sum
#print axioms originalFrameField_covariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
