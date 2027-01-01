import P029ActualSC28Consumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC33

universe uRaw36

/-! The concrete SC36 receiving objects. SC34 and SC35 are separate upstream
packages: their precise original output fields remain explicit below. No
SC28 comparison is an input. The carrier is the actual forget-map image,
and all homological arguments are the original DR04/cap values. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261024
open SC01

def zeta (x : TargetSpectralPoint) : ℂ :=
  KnotHolonomy.ProofContracts20261013.Classical.spectralUnit x.omega

def eta (x : TargetSpectralPoint) : ℂ := (zeta x)⁻¹

def sourceW (x : TargetSpectralPoint) : Matrix (Fin 2) (Fin 2) ℤ :=
  SourcePairingTranspose.actualSourceGaussMatrixZ x.m (by have := x.hm; omega)

def sourceMatrix (x : TargetSpectralPoint) : Matrix (Fin 2) (Fin 2) ℂ :=
  SourcePairingTranspose.actualSourceLTMatrix x.m (by have := x.hm; omega) (zeta x)

def membraneMatrix (x : TargetSpectralPoint) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (1-star (eta x)) * (sourceW x i j : ℂ) +
    (1-eta x) * (sourceW x j i : ℂ)

def firstMatrixPair (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v w : MP01Port.SheetSum.CapVector) : ℂ :=
  ∑ i, ∑ j, star (v i) * M i j * w j

/-- Exactly SC34's separately supplied normalized membrane identity. The
map is the original SC33 finite membrane sum; it is not rescaled. -/
structure OriginalSC34Output (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : ℕ) : Prop where
  normalized_membrane : ∀ v w : MP01Port.SheetSum.CapVector,
    ((1 / ((p+1 : ℕ) : ℝ) : ℝ) : ℂ) *
      SC28.Q_Z x d (p+1) (Nat.succ_pos p)
        (MP01Port.actualCapEigenClass x d p (eta x) v)
        (MP01Port.actualCapEigenClass x d p (eta x) w) =
      firstMatrixPair (membraneMatrix x) v w

/-- The exact retained rank-two SOURCE signature output, not an arbitrary
matrix signature or an SC28 scalar comparison. -/
structure OriginalSC35Output (x : TargetSpectralPoint) : Prop where
  signature : SourceLTSignature x.m x.hm x.omega = -2

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn

abbrev ActualImage := ↥(forgetRelative x d n hn 2).range

def actualImage (a : HRel x d n hn 2) : ActualImage x d n hn :=
  ⟨forgetRelative x d n hn 2 a, a, rfl⟩

/-- The positive convention on the literal SC19/SC10 image. The explicit
minus sign reverses SC10's historical -1/n convention exactly once. -/
def actualImagePlus (v w : ActualImage x d n hn) : ℂ :=
  - (SC10.relativeForgetImageForm x d n hn v w)

def actualImageMinus (v w : ActualImage x d n hn) : ℂ :=
  - actualImagePlus x d n hn v w

theorem actualImagePlus_relative (a b : HRel x d n hn 2) :
    actualImagePlus x d n hn (actualImage x d n hn a) (actualImage x d n hn b) =
      SC28.Q_rel_pos x d n hn a b := by
  unfold actualImagePlus SC10.relativeForgetImageForm
  rw [SC10.originalImageForm_read _ _ _ a _ _ rfl]
  rfl

theorem actualImageMinus_original (v w : ActualImage x d n hn) :
    actualImageMinus x d n hn v w = SC10.relativeForgetImageForm x d n hn v w := by
  simp only [actualImageMinus, actualImagePlus, neg_neg]

def actualHomologicalClass
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (a : HRel x d n hn 2) : SC28.OriginalHomology x d n :=
  SC28.D_Z x d n hn ((actualDR04Data x d n hn raw).DR_rel 2 a)

/-- The original same-parameter P029 theorem is retained verbatim: zeta is
an eigenvalue of the inverse-base homology action. -/
theorem actualHomologicalClass_inverseBase
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (a : SC28.RelativeFormEta x d n hn (zeta x)) :
    P029SC28.inverseBaseDeck x d n hn (actualHomologicalClass x d n hn raw a.val) =
      zeta x • actualHomologicalClass x d n hn raw a.val :=
  (SC28.actualDR04HomologicalEta x d n hn raw (zeta x) a).property

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC36P035
