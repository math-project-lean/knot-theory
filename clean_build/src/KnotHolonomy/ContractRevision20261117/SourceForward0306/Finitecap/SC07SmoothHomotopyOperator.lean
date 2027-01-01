import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07NativePrismIdentity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07HomotopySlice
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CochainHomotopyQuotient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "IP" => I.prod 𝓘(ℝ,ℝ)
variable (hc : Convex ℝ (range I)) (hclosed : IsClosed (range I))
local notation "VV" => (fun k : ℕ => (NativeSmooth (M := M) I k : Type _))
local instance homotopyNativeGroup : ∀ k, AddCommGroup (VV k) :=
  fun k => (NativeSmooth (M := M) I k).addCommGroup
local instance homotopyNativeModule : ∀ k, Module ℂ (VV k) :=
  fun k => (NativeSmooth (M := M) I k).module

def smoothHomotopyLower {F : M × ℝ → M} (hf : ContMDiff IP I ∞ F) (k : ℕ) :
    NativeSmooth (M := M) I (k+1) →ₗ[ℂ] NativeSmooth (M := M) I k :=
  (nativePrism I hc hclosed k).comp (nativeSmoothPullback I IP (f := F) hf (k+1))

def smoothHomotopyOperator {F : M × ℝ → M} (hf : ContMDiff IP I ∞ F)
    {a b : M → M} (ha : ContMDiff I I ∞ a) (hb : ContMDiff I I ∞ b) (h0 : ∀ p, F (p,0) = a p) (h1 : ∀ p, F (p,1) = b p) :
    EndpointCochainHomotopy (V := VV) (W := VV) (nativeD I) (nativeD I)
      (nativeSmoothPullback I I hb) (nativeSmoothPullback I I ha) where
  lower := smoothHomotopyLower I hc hclosed hf
  degreeZero := by
    ext c : 1
    have D0 := LinearMap.congr_fun (nativeD_pullback I IP (f := F) hf 0) c
    have B := LinearMap.congr_fun (nativeHomotopy_slice I hf 1 0 hb h1) c
    have A := LinearMap.congr_fun (nativeHomotopy_slice I hf 0 0 ha h0) c
    have P := nativePrism_signed_zero I hc hclosed (nativeSmoothPullback I IP (f := F) hf 0 c)
    change nativeD IP 0 (nativeSmoothPullback I IP (f := F) hf 0 c) =
      nativeSmoothPullback I IP (f := F) hf 1 (nativeD I 0 c) at D0
    change timeSlicePullback I 0 1 (nativeSmoothPullback I IP (f := F) hf 0 c) =
      nativeSmoothPullback I I hb 0 c at B
    change timeSlicePullback I 0 0 (nativeSmoothPullback I IP (f := F) hf 0 c) =
      nativeSmoothPullback I I ha 0 c at A
    rw [D0,B,A] at P
    exact P.symm
  degreeSucc := by
    intro k
    ext c : 1
    have D1 := LinearMap.congr_fun (nativeD_pullback I IP (f := F) hf (k+1)) c
    have B := LinearMap.congr_fun (nativeHomotopy_slice I hf 1 (k+1) hb h1) c
    have A := LinearMap.congr_fun (nativeHomotopy_slice I hf 0 (k+1) ha h0) c
    have P := nativePrism_signed I hc hclosed k (nativeSmoothPullback I IP (f := F) hf (k+1) c)
    change nativeD IP (k+1) (nativeSmoothPullback I IP (f := F) hf (k+1) c) =
      nativeSmoothPullback I IP (f := F) hf (k+2) (nativeD I (k+1) c) at D1
    change timeSlicePullback I (k+1) 1 (nativeSmoothPullback I IP (f := F) hf (k+1) c) =
      nativeSmoothPullback I I hb (k+1) c at B
    change timeSlicePullback I (k+1) 0 (nativeSmoothPullback I IP (f := F) hf (k+1) c) =
      nativeSmoothPullback I I ha (k+1) c at A
    rw [D1,B,A] at P
    exact P.symm

#print axioms smoothHomotopyLower
#print axioms smoothHomotopyOperator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
