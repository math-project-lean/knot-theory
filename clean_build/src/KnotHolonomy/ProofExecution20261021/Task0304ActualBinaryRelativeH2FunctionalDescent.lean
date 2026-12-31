import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris
import KnotHolonomy.ProofExecution20261021.Task0304ActualArbitraryRelativeH1Zero
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. Descent for TWO actual open sets covering an
actual space. All groups and inclusion maps are the original standard
singular relative objects with integerCoefficient.u in ModuleCat.u Z.

The signed actual Mayer--Vietoris first map gives the relations, while its
actual second map is surjective when the genuine overlap relative H1 is zero.
The compatible input functionals kill those relations, and the genuine kernel
quotient constructs the unique functional on the ORIGINAL target H2.

The basis and original-packet consumers derive the needed relative H1 from
genuine local topology. Input local functionals and their compatibility remain
honest inputs: no global Thom functional, arbitrary-cover gluing, W/framing,
fixed Gauss result, or extra 03.04 core completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBinaryRelativeH2FunctionalDescent

open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualRelativeMayerVietoris Task0304ActualLocalPathReplacement
open Task0304ActualGeometricPathAvoidance Task0304ActualArbitraryRelativeH1Zero
open Task0304BallSafeDependentPacket

private abbrev LocalH2 (X : Type u) [TopologicalSpace X] (A U : Set X) :
    ModuleCat.{u} ℤ :=
  (actualSubsetSourcePair X U A).homology integerCoefficient.{u} 2

private abbrev GlobalH2 (X : Type u) [TopologicalSpace X] (A : Set X) :
    ModuleCat.{u} ℤ :=
  (actualSingularPair X A).homology integerCoefficient.{u} 2

/-- A linear sum on the ACTUAL categorical biproduct; its target may have
smaller universe than the original relative groups. -/
private def sumFunctional (M N : ModuleCat.{u} ℤ)
    (f : M →ₗ[ℤ] ℤ) (g : N →ₗ[ℤ] ℤ) : ((M ⊞ N : ModuleCat.{u} ℤ)) →ₗ[ℤ] ℤ :=
  f.comp (biprod.fst : M ⊞ N ⟶ M).hom +
    g.comp (biprod.snd : M ⊞ N ⟶ N).hom

private theorem sumFunctional_inl (M N : ModuleCat.{u} ℤ)
    (f : M →ₗ[ℤ] ℤ) (g : N →ₗ[ℤ] ℤ) (a : M) :
    sumFunctional M N f g ((biprod.inl : M ⟶ M ⊞ N).hom a) = f a := by
  have hf : (biprod.fst : M ⊞ N ⟶ M).hom
      ((biprod.inl : M ⟶ M ⊞ N).hom a) = a := by
    change ((biprod.inl : M ⟶ M ⊞ N) ≫ biprod.fst).hom a = a
    simp only [biprod.inl_fst, ModuleCat.hom_id, LinearMap.id_apply]
  have hg : (biprod.snd : M ⊞ N ⟶ N).hom
      ((biprod.inl : M ⟶ M ⊞ N).hom a) = 0 := by
    change ((biprod.inl : M ⟶ M ⊞ N) ≫ biprod.snd).hom a = 0
    simp only [biprod.inl_snd, ModuleCat.hom_zero, LinearMap.zero_apply]
  change f ((biprod.fst : M ⊞ N ⟶ M).hom
      ((biprod.inl : M ⟶ M ⊞ N).hom a)) +
    g ((biprod.snd : M ⊞ N ⟶ N).hom
      ((biprod.inl : M ⟶ M ⊞ N).hom a)) = f a
  rw [hf, hg, map_zero, add_zero]

private theorem sumFunctional_inr (M N : ModuleCat.{u} ℤ)
    (f : M →ₗ[ℤ] ℤ) (g : N →ₗ[ℤ] ℤ) (b : N) :
    sumFunctional M N f g ((biprod.inr : N ⟶ M ⊞ N).hom b) = g b := by
  have hf : (biprod.fst : M ⊞ N ⟶ M).hom
      ((biprod.inr : N ⟶ M ⊞ N).hom b) = 0 := by
    change ((biprod.inr : N ⟶ M ⊞ N) ≫ biprod.fst).hom b = 0
    simp only [biprod.inr_fst, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hg : (biprod.snd : M ⊞ N ⟶ N).hom
      ((biprod.inr : N ⟶ M ⊞ N).hom b) = b := by
    change ((biprod.inr : N ⟶ M ⊞ N) ≫ biprod.snd).hom b = b
    simp only [biprod.inr_snd, ModuleCat.hom_id, LinearMap.id_apply]
  change f ((biprod.fst : M ⊞ N ⟶ M).hom
      ((biprod.inr : N ⟶ M ⊞ N).hom b)) +
    g ((biprod.snd : M ⊞ N ⟶ N).hom
      ((biprod.inr : N ⟶ M ⊞ N).hom b)) = g b
  rw [hf, hg, map_zero, zero_add]

/-- Internal kernel quotient, canonically identified with the SAME target. -/
private theorem unique_linear_descent
    {B C : Type u} [AddCommGroup B] [AddCommGroup C]
    [Module ℤ B] [Module ℤ C]
    (g : B →ₗ[ℤ] C) (hg : Function.Surjective g)
    (phi : B →ₗ[ℤ] ℤ) (hker : LinearMap.ker g ≤ LinearMap.ker phi) :
    ∃! ell : C →ₗ[ℤ] ℤ, ell.comp g = phi := by
  classical
  letI : Module ℤ (B ⧸ LinearMap.ker g) := Submodule.Quotient.module _
  let ell : C →ₗ[ℤ] ℤ :=
    ((LinearMap.ker g).liftQ phi hker).comp
      (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hfac : ell.comp g = phi := by
    ext b
    change ((LinearMap.ker g).liftQ phi hker)
      ((g.quotKerEquivOfSurjective hg).symm (g b)) = phi b
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨ell, hfac, ?_⟩
  intro k hk
  ext c
  obtain ⟨b, rfl⟩ := hg c
  have hkpoint := congrArg (fun h : B →ₗ[ℤ] ℤ => h b) hk
  have hepoint := congrArg (fun h : B →ₗ[ℤ] ℤ => h b) hfac
  simpa only [LinearMap.comp_apply] using hkpoint.trans hepoint.symm

private theorem actualSecond_surjective (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (hZero : IsZero ((actualSubsetSourcePair X (U ∩ V) A).homology
      integerCoefficient.{u} 1)) :
    Function.Surjective (actualRelativeMVSecond X U V A 2).hom := by
  have hdelta : actualRelativeMVBoundary X U V A hU hV hcover = 0 :=
    hZero.eq_of_tgt _ _
  have hexact := (actual_relative_mayer_vietoris_h2_exact X U V A hU hV hcover).2.2.2
  intro z
  have hz : z ∈ LinearMap.ker
      (actualRelativeMVBoundary X U V A hU hV hcover).hom := by
    rw [hdelta]
    simp
  rw [← hexact] at hz
  exact hz

private theorem actualSecond_inl (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (a : LocalH2 X A U) :
    (actualRelativeMVSecond X U V A 2).hom
      ((biprod.inl : LocalH2 X A U ⟶ LocalH2 X A U ⊞ LocalH2 X A V).hom a) =
      (SSetPair.homologyMap (actualSubsetPairMap X U A) integerCoefficient.{u} 2).hom a := by
  change ((biprod.inl : LocalH2 X A U ⟶ LocalH2 X A U ⊞ LocalH2 X A V) ≫
    actualRelativeMVSecond X U V A 2).hom a = _
  simp only [actualRelativeMVSecond, biprod.inl_desc]

private theorem actualSecond_inr (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (b : LocalH2 X A V) :
    (actualRelativeMVSecond X U V A 2).hom
      ((biprod.inr : LocalH2 X A V ⟶ LocalH2 X A U ⊞ LocalH2 X A V).hom b) =
      (SSetPair.homologyMap (actualSubsetPairMap X V A) integerCoefficient.{u} 2).hom b := by
  change ((biprod.inr : LocalH2 X A V ⟶ LocalH2 X A U ⊞ LocalH2 X A V) ≫
    actualRelativeMVSecond X U V A 2).hom b = _
  simp only [actualRelativeMVSecond, biprod.inr_desc]

private theorem actualSecond_apply (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (b : ((LocalH2 X A U ⊞ LocalH2 X A V : ModuleCat.{u} ℤ))) :
    (actualRelativeMVSecond X U V A 2).hom b =
      (SSetPair.homologyMap (actualSubsetPairMap X U A) integerCoefficient.{u} 2).hom
        ((biprod.fst : LocalH2 X A U ⊞ LocalH2 X A V ⟶ LocalH2 X A U).hom b) +
      (SSetPair.homologyMap (actualSubsetPairMap X V A) integerCoefficient.{u} 2).hom
        ((biprod.snd : LocalH2 X A U ⊞ LocalH2 X A V ⟶ LocalH2 X A V).hom b) := by
  simp only [actualRelativeMVSecond, biprod.desc_eq, ModuleCat.hom_add,
    ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply]

/-- Compatibility kills the ORIGINAL signed first map (i,-j). -/
private theorem sumFunctional_kills_first (X : Type u) [TopologicalSpace X]
    (U V A : Set X)
    (lambdaU : LocalH2 X A U →ₗ[ℤ] ℤ) (lambdaV : LocalH2 X A V →ₗ[ℤ] ℤ)
    (hcompat : lambdaU.comp
        (SSetPair.homologyMap
          (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
          integerCoefficient.{u} 2).hom =
      lambdaV.comp
        (SSetPair.homologyMap
          (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
          integerCoefficient.{u} 2).hom) :
    (sumFunctional (LocalH2 X A U) (LocalH2 X A V) lambdaU lambdaV).comp
      (actualRelativeMVFirst X U V A 2).hom = 0 := by
  apply LinearMap.ext
  intro z
  have hfst :
      (biprod.fst : LocalH2 X A U ⊞ LocalH2 X A V ⟶ LocalH2 X A U).hom
          ((actualRelativeMVFirst X U V A 2).hom z) =
        (SSetPair.homologyMap
          (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
          integerCoefficient.{u} 2).hom z := by
    change (actualRelativeMVFirst X U V A 2 ≫ biprod.fst).hom z = _
    simp only [actualRelativeMVFirst, biprod.lift_fst]
  have hsnd :
      (biprod.snd : LocalH2 X A U ⊞ LocalH2 X A V ⟶ LocalH2 X A V).hom
          ((actualRelativeMVFirst X U V A 2).hom z) =
        -(SSetPair.homologyMap
          (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
          integerCoefficient.{u} 2).hom z := by
    change (actualRelativeMVFirst X U V A 2 ≫ biprod.snd).hom z = _
    simp only [actualRelativeMVFirst, biprod.lift_snd, ModuleCat.hom_neg,
      LinearMap.neg_apply]
  have hz := congrArg
    (fun f : ((actualSubsetSourcePair X (U ∩ V) A).homology
      integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ => f z) hcompat
  change lambdaU _ = lambdaV _ at hz
  change lambdaU _ + lambdaV _ = 0
  rw [hfst, hsnd, map_neg, hz, add_neg_cancel]

/-- There is a UNIQUE original-target functional with the two prescribed
actual restrictions. The H1-zero premise is honest in this algebraic form. -/
theorem actual_binary_open_relative_h2_functional_descent :
    ∀ (X : Type u) [TopologicalSpace X] (A U V : Set X)
      (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
      (hZero : IsZero ((actualSubsetSourcePair X (U ∩ V) A).homology
        integerCoefficient.{u} 1))
      (lambdaU : ((actualSubsetSourcePair X U A).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (lambdaV : ((actualSubsetSourcePair X V A).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (hcompat : lambdaU.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
            integerCoefficient.{u} 2).hom =
        lambdaV.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
            integerCoefficient.{u} 2).hom),
      ∃! lambda : ((actualSingularPair X A).homology
          integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ,
        lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X U A)
            integerCoefficient.{u} 2).hom = lambdaU ∧
        lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X V A)
            integerCoefficient.{u} 2).hom = lambdaV := by
  intro X _ A U V hU hV hcover hZero lambdaU lambdaV hcompat
  classical
  let B : ModuleCat.{u} ℤ := LocalH2 X A U ⊞ LocalH2 X A V
  let g : B →ₗ[ℤ] GlobalH2 X A := (actualRelativeMVSecond X U V A 2).hom
  let phi : B →ₗ[ℤ] ℤ := sumFunctional (LocalH2 X A U) (LocalH2 X A V) lambdaU lambdaV
  have hsurj : Function.Surjective g := actualSecond_surjective X U V A hU hV hcover hZero
  have hkill : phi.comp (actualRelativeMVFirst X U V A 2).hom = 0 :=
    sumFunctional_kills_first X U V A lambdaU lambdaV hcompat
  have hker : LinearMap.ker g ≤ LinearMap.ker phi := by
    intro b hb
    have heq := (actual_relative_mayer_vietoris_h2_exact X U V A hU hV hcover).2.1
    have hrange : b ∈ LinearMap.range (actualRelativeMVFirst X U V A 2).hom := by
      rw [heq]
      exact hb
    obtain ⟨z, rfl⟩ := hrange
    change phi ((actualRelativeMVFirst X U V A 2).hom z) = 0
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f => f z) hkill
  obtain ⟨lambda, hfactor, hUnique⟩ := unique_linear_descent g hsurj phi hker
  have hleft : lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X U A)
      integerCoefficient.{u} 2).hom = lambdaU := by
    apply LinearMap.ext
    intro a
    have ha := congrArg (fun f => f
      ((biprod.inl : LocalH2 X A U ⟶ B).hom a)) hfactor
    change lambda ((actualRelativeMVSecond X U V A 2).hom
        ((biprod.inl : LocalH2 X A U ⟶ B).hom a)) =
      sumFunctional (LocalH2 X A U) (LocalH2 X A V) lambdaU lambdaV
        ((biprod.inl : LocalH2 X A U ⟶ B).hom a) at ha
    rw [actualSecond_inl, sumFunctional_inl] at ha
    exact ha
  have hright : lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X V A)
      integerCoefficient.{u} 2).hom = lambdaV := by
    apply LinearMap.ext
    intro a
    have ha := congrArg (fun f => f
      ((biprod.inr : LocalH2 X A V ⟶ B).hom a)) hfactor
    change lambda ((actualRelativeMVSecond X U V A 2).hom
        ((biprod.inr : LocalH2 X A V ⟶ B).hom a)) =
      sumFunctional (LocalH2 X A U) (LocalH2 X A V) lambdaU lambdaV
        ((biprod.inr : LocalH2 X A V ⟶ B).hom a) at ha
    rw [actualSecond_inr, sumFunctional_inr] at ha
    exact ha
  refine ⟨lambda, ⟨hleft, hright⟩, ?_⟩
  intro psi hpsi
  apply hUnique
  apply LinearMap.ext
  intro b
  have hu := congrArg (fun f => f
    ((biprod.fst : B ⟶ LocalH2 X A U).hom b)) hpsi.1
  have hv := congrArg (fun f => f
    ((biprod.snd : B ⟶ LocalH2 X A V).hom b)) hpsi.2
  change psi ((actualRelativeMVSecond X U V A 2).hom b) = phi b
  rw [actualSecond_apply, map_add]
  change psi _ = lambdaU _ at hu
  change psi _ = lambdaV _ at hv
  rw [hu, hv]
  rfl

private def nestedSubsetHomeomorph {X : Type u} [TopologicalSpace X]
    (W B : Set X) (hBW : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, hBW y.property⟩, y.property⟩
  left_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Genuine geometry is inherited by the same open subtype, including empty
or disconnected ambient spaces. -/
private theorem puncturedBasis_open_subtype {X : Type u} [TopologicalSpace X]
    {A : Set X} (hB : PuncturedContractibleBasis A) (W : Set X) (hW : IsOpen W) :
    PuncturedContractibleBasis ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  intro x O hO hxO
  let OX : Set X := (fun w : ↥W => (w : X)) '' O
  have hOX : IsOpen OX := hW.isOpenMap_subtype_val O hO
  have hxOX : (x : X) ∈ OX := ⟨x, hxO, rfl⟩
  obtain ⟨B,hBopen,hxB,hBOX,hBC,hBPC⟩ := hB x.val OX hOX hxOX
  have hBW : B ⊆ W := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := hBOX hy
    exact w.property
  let U : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := hBOX hy
    have hzy' : z = y := Subtype.ext hzy
    simpa only [hzy'] using hz
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace ↥(A ∩ B) := hBPC
  refine ⟨U,hBopen.preimage continuous_subtype_val,hxB,hUO,?_,?_⟩
  · exact (nestedSubsetHomeomorph W B hBW).contractibleSpace
  · change PathConnectedSpace ↥((fun w : ↥W => (w : X)) ⁻¹' (A ∩ B))
    exact (nestedSubsetHomeomorph W (A ∩ B)
      (fun y hy => hBW hy.2)).symm.pathConnectedSpace

/-- The H1-zero premise in the preceding form is now DERIVED from genuine
local topology rather than assumed. -/
theorem actual_binary_open_relative_h2_functional_descent_of_basis :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (hA : IsOpen A)
      (hB : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
        ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ O ∧
          ContractibleSpace ↥B ∧ PathConnectedSpace ↥(A ∩ B))
      (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
      (hcover : U ∪ V = Set.univ)
      (lambdaU : ((actualSubsetSourcePair X U A).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (lambdaV : ((actualSubsetSourcePair X V A).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (hcompat : lambdaU.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
            integerCoefficient.{u} 2).hom =
        lambdaV.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
            integerCoefficient.{u} 2).hom),
      ∃! lambda : ((actualSingularPair X A).homology
          integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ,
        lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X U A)
            integerCoefficient.{u} 2).hom = lambdaU ∧
        lambda.comp (SSetPair.homologyMap (actualSubsetPairMap X V A)
            integerCoefficient.{u} 2).hom = lambdaV := by
  intro X _ A hA hB U V hU hV hcover lambdaU lambdaV hcompat
  have hZero : IsZero ((actualSubsetSourcePair X (U ∩ V) A).homology
      integerCoefficient.{u} 1) := by
    change IsZero ((actualSingularPair ↥(U ∩ V)
      (actualIntersectionInU X (U ∩ V) A)).homology integerCoefficient.{u} 1)
    exact actual_standard_relative_h1_isZero
      (hA.preimage continuous_subtype_val)
      (puncturedBasis_open_subtype hB (U ∩ V) (hU.inter hV))
  exact actual_binary_open_relative_h2_functional_descent
    X A U V hU hV hcover hZero lambdaU lambdaV hcompat

/-- ALL original broad witnesses, every SAME P and every actual open physical
W supply the geometry. The compatible input local functions are still explicit
inputs; this is binary descent, not existence of a global Thom functional. -/
theorem ball_safe_packet_actual_binary_relative_h2_functional_descent :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (W : Set SphereChart.E4) (hW : IsOpen W)
      (U V : Set (ULift.{u} ↥W)) (hU : IsOpen U) (hV : IsOpen V)
      (hcover : U ∪ V = Set.univ)
      (lambdaU : ((actualSubsetSourcePair (ULift.{u} ↥W) U
        (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (lambdaV : ((actualSubsetSourcePair (ULift.{u} ↥W) V
        (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)).homology
        integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (hcompat : lambdaU.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap (ULift.{u} ↥W) (U ∩ V) U
              (fun x : ULift.{u} ↥W => x.down.val ∉ P.K) Set.inter_subset_left)
            integerCoefficient.{u} 2).hom =
        lambdaV.comp
          (SSetPair.homologyMap
            (actualRelativeSubsetMap (ULift.{u} ↥W) (U ∩ V) V
              (fun x : ULift.{u} ↥W => x.down.val ∉ P.K) Set.inter_subset_right)
            integerCoefficient.{u} 2).hom),
      ∃! lambda : ((actualSingularPair (ULift.{u} ↥W)
          (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)).homology
          integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ,
        lambda.comp (SSetPair.homologyMap
            (actualSubsetPairMap (ULift.{u} ↥W) U
              (fun x : ULift.{u} ↥W => x.down.val ∉ P.K))
            integerCoefficient.{u} 2).hom = lambdaU ∧
        lambda.comp (SSetPair.homologyMap
            (actualSubsetPairMap (ULift.{u} ↥W) V
              (fun x : ULift.{u} ↥W => x.down.val ∉ P.K))
            integerCoefficient.{u} 2).hom = lambdaV := by
  intro e c m hm h2 w P W hW U V hU hV hcover lambdaU lambdaV hcompat
  have hK : IsClosed P.K := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  exact actual_binary_open_relative_h2_functional_descent_of_basis
    (ULift.{u} ↥W) (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)
    (actual_liftedComplement_isOpen P.K hK W)
    (actualPuncturedContractibleBasisA c P.K hK hCharts W hW)
    U V hU hV hcover lambdaU lambdaV hcompat

end KnotHolonomy.ProofExecution20261021.Task0304ActualBinaryRelativeH2FunctionalDescent
