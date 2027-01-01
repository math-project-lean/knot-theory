import SC25OriginalClipReadback

/-! Literal cycle-level rationalization of a continuous relative image.
The original coefficient map and original relative homology map are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (k : ℕ) {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : MapsTo (⇑f) A B)

def rationalImageCycle (z : (integralRelativeChains A).cycles k) :
    ((DG01.RationalCap.qSubsetPair B).chainComplex DG01.coeff).cycles k :=
  PD06.rationalCycleFromIntegral (DG01.RationalCap.rationalizeRelative B) k
    ((HomologicalComplex.cyclesMap (integralRelativeChainMap f hf) k).hom z)

theorem rationalImageCycle_value (z : (integralRelativeChains A).cycles k)
    (c : (integralSingularChains X).X k)
    (hz : ((integralRelativeChains A).iCycles k).hom z =
      ((integralRelativeChainSequence A).g.f k).hom c) :
    (((DG01.RationalCap.qSubsetPair B).chainComplex DG01.coeff).iCycles k).hom
      (rationalImageCycle k f hf z) =
    ((DG01.RationalCap.qSubsetπ B).f k).hom
      (((DG01.RationalCap.basisCoefficientChain Y).f k).hom
        (((integralSingularChainMap f).f k).hom c)) := by
  unfold rationalImageCycle
  rw [PD06.rationalCycleFromIntegral_i]
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (integralRelativeChainMap f hf) k) z
  change ((integralRelativeChains B).iCycles k).hom
      ((HomologicalComplex.cyclesMap (integralRelativeChainMap f hf) k).hom z) =
    ((integralRelativeChainMap f hf).f k).hom
      (((integralRelativeChains A).iCycles k).hom z) at hi
  rw [hi,hz]
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun F => F.f k) (integralRelativeChainMap_π f hf)) c
  change ((integralRelativeChainMap f hf).f k).hom
      (((integralRelativeChainSequence A).g.f k).hom c) =
    ((integralRelativeChainSequence B).g.f k).hom
      (((integralSingularChainMap f).f k).hom c) at hp
  rw [hp]
  exact ConcreteCategory.congr_hom
    (congrArg (fun F => F.f k) (DG01.RationalCap.rationalizeRelative_proj B))
    (((integralSingularChainMap f).f k).hom c)

theorem rationalImageCycle_class (z : (integralRelativeChains A).cycles k) :
    (((DG01.RationalCap.qSubsetPair B).chainComplex DG01.coeff).homologyπ k).hom
      (rationalImageCycle k f hf z) =
    (DG01.RationalCap.integerToRationalRelativeH B k).hom
      (integralRelativeHomologyMap k f hf
        (((integralRelativeChains A).homologyπ k).hom z)) := by
  unfold rationalImageCycle
  rw [PD06.rationalCycleFromIntegral_π]
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralRelativeChainMap f hf) k) z
  change integralRelativeHomologyMap k f hf
      (((integralRelativeChains A).homologyπ k).hom z) =
    ((integralRelativeChains B).homologyπ k).hom
      ((HomologicalComplex.cyclesMap (integralRelativeChainMap f hf) k).hom z) at h
  change (DG01.RationalCap.integerToRationalRelativeH B k).hom
      (((integralRelativeChains B).homologyπ k).hom
        ((HomologicalComplex.cyclesMap (integralRelativeChainMap f hf) k).hom z)) = _
  exact congrArg (DG01.RationalCap.integerToRationalRelativeH B k).hom h.symm

theorem rationalImageClass_natural (z : integralRelativeHomology k A) :
    (DG01.RationalCap.integerToRationalRelativeH B k).hom
      (integralRelativeHomologyMap k f hf z) =
    (HomologicalComplex.homologyMap (DG01.RationalCap.qSubsetMap f hf) k).hom
      ((DG01.RationalCap.integerToRationalRelativeH A k).hom z) :=
  ConcreteCategory.congr_hom (DG01.RationalCap.integerToRationalRelativeH_natural f hf k) z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
