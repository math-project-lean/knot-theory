import NeckPieces
import PhysicalSlots
import CapVanishing
import JetGap
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "SA" => S.atlas
local notation "DW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "SW" => coreEquiv (S.ordered 1).toNativeLinearTransport S.weight
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)
local notation "j1" => NativeOrdered (SA).dimension 1 (S.colour j)
local notation "ij" => (DA).projection i x
local notation "jy" => (SA).projection j y

local notation "pD" => (DA).projection i
local notation "pS" => (SA).projection j

theorem derivative_copy
    (hx : x ∈ (DA).domain i) (hy : y ∈ (SA).domain j)
    (φ : (DA).Model → (SA).Model)
    (T : (DA).Model → D.colour i →L[ℝ] S.colour j)
    (f : D.Base → ℝ) (s : S.SourceCore) (r : D.SourceCore)
    (hyx : φ x = y)
    (hφ : DifferentiableAt ℝ φ x)
    (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hT : DifferentiableAt ℝ T x)
    (hk : DifferentiableAt ℝ (fun z => f (pD z)) x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hJ : ∀ u, T x u = J.symm u)
    (hcol : ∀ v u, T x (D.connection.coefficient i x v u) =
      fderiv ℝ T x v u + S.connection.coefficient j y (L v) (T x u))
    (hmet : ∀ v u, L (D.connection.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j y (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 x, f (pD z) ≠ 0 → D.weight.val (pD z) = S.weight.val (pS (φ z)))
    (he : ∀ᶠ z in 𝓝 x, ∀ v, T z (r.val i z ![v]) =
      f (pD z) • s.val j (φ z) ![fderiv ℝ φ z v]) :
    ∀ v w, J.symm (orderedCovariantTensor D.connection i (((DW) r).val i) x ![v,w]) =
      f (ij) • orderedCovariantTensor S.connection j (((SW) s).val j) y ![L v,L w] +
      slope D f i x v • (((SW) s).val j y ![L w]) := by
  subst y
  let R := ((DW) r).val i
  let U := ((SW) s).val j
  have hd : DifferentiableAt ℝ R x :=
    ((NativeCompactCore.core_smooth ((DW) r) i).differentiableOn (by simp)).differentiableAt
      (((DA).domain_open i).mem_nhds hx)
  have hs : DifferentiableAt ℝ U (φ x) :=
    ((NativeCompactCore.core_smooth ((SW) s) j).differentiableOn (by simp)).differentiableAt
      (((SA).domain_open j).mem_nhds hy)
  let E : i1 →L[ℝ] (DA).Model →L[ℝ] D.colour i := asLine
  let F : j1 →L[ℝ] (SA).Model →L[ℝ] S.colour j := asLine
  have h₁ : DifferentiableAt ℝ (fun z => asLine (R z)) x := E.differentiableAt.comp x hd
  have h₂ : DifferentiableAt ℝ (fun z => asLine (U z)) (φ x) := F.differentiableAt.comp (φ x) hs
  have h₃ : ∀ᶠ z in 𝓝 x, ∀ v, T z (asLine (R z) v) =
      f (pD z) • asLine (U (φ z)) (fderiv ℝ φ z v) := by
    filter_upwards [hw,he] with z hz hez
    intro v
    rw [asLine_apply,asLine_apply]
    change T z (D.weight.val (pD z) • r.val i z ![v]) =
      f (pD z) • S.weight.val (pS (φ z)) • s.val j (φ z) ![fderiv ℝ φ z v]
    rw [map_smul,hez,smul_comm (D.weight.val (pD z)) (f (pD z))]
    by_cases h : f (pD z) = 0
    · simp only [h,zero_smul]
    rw [hz h]
  intro v w
  have h := read_connection hφ hφ' hT hk h₁ h₂ h₃
    (D.connection.coefficient i x) (S.connection.coefficient j (φ x))
    (D.connection.christoffel i x) (S.connection.christoffel j (φ x))
    (by rw [hL]; exact hcol) (by rw [hL]; exact hmet) v w
  rw [hL,hJ] at h
  rw [covariant_asLine D.connection i R x hd, covariant_asLine S.connection j U (φ x) hs]
  simp only [asLine_apply] at h ⊢
  exact h

/-- The cutoff vanishes at a critical point when its value is zero.
Only active weights have to match. Both the tangent map and fibre gauge may vary. -/
theorem natural_symbol
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (hx : x ∈ (DA).domain i) (hy : y ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hg : ∀ v w, S.metric.tensor j y (L v) (L w) = D.metric.tensor i x v w)
    (hstar : StarCopy D.hodge i x S.hodge j y L J)
    (φ : (DA).Model → (SA).Model)
    (T : (DA).Model → D.colour i →L[ℝ] S.colour j)
    (f : D.Base → ℝ) (hf : ∀ p, 0 ≤ f p)
    (s : S.SourceCore) (r : D.SourceCore) (t : D.TargetCore)
    (hyx : φ x = y)
    (hφ : DifferentiableAt ℝ φ x)
    (hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x)
    (hT : DifferentiableAt ℝ T x)
    (hk : DifferentiableAt ℝ (fun z => f (pD z)) x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hJ : ∀ u, T x u = J.symm u)
    (hcol : ∀ v u, T x (D.connection.coefficient i x v u) =
      fderiv ℝ T x v u + S.connection.coefficient j y (L v) (T x u))
    (hmet : ∀ v u, L (D.connection.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j y (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 x, f (pD z) ≠ 0 → D.weight.val (pD z) = S.weight.val (pS (φ z)))
    (he : ∀ᶠ z in 𝓝 x, ∀ v, T z (r.val i z ![v]) =
      f (pD z) • s.val j (φ z) ![fderiv ℝ φ z v])
    (hobs : observe D i x t =
      let u := observe S j y (nativeCore S CL s)
      f (ij) • (J u.1, P030GG42Retained.alternatingPullbackEquiv 2 L J u.2)) :
    SymbolAt D (nativeCore D BL r - t) f (ij) (sourceEnergy S 0 s (jy)) :=
  jet_gap D S i x j y L J BL CL hx hy e hg hstar f hf s r t
    (by rw [← hyx]; exact hw.self_of_nhds)
    (derivative_copy D S i x j y L J hx hy φ T f s r hyx hφ hφ' hT hk hL hJ hcol hmet hw he)
    hobs

#print axioms derivative_copy
#print axioms natural_symbol
end Knot036.Cutoff
end
