import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaH1CapSurjection
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import KnotHolonomy.Handoff20261011.TargetSeifertPairing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
Actual original-F H1 connector on the SAME accepted physical packet. The
original cap-to-F map is fixed by its actual subtype inclusion after the
existing ULift comparison. Surjectivity and the rank bound use only the
original local genus-zero branch; no geometric pairing-zero claim is made.
-/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualOriginalFH1Connector
open Set Function _root_.Topology Manifold IsManifold CategoryTheory
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition SurfaceHomology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
open Task0304OriginalSurfacePositiveRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint
open Task0304OriginalSliceGloballyCapturedUnionBothSeams
open Task0304OriginalSliceActualCompactSigmaPhysicalCover
open Task0304OriginalSliceActualSigmaOverlapPath
open Task0304OriginalSliceActualSigmaCapRightHomotopies
open Task0304OriginalSliceActualSigmaH1CapSurjection
open Task0304OriginalSurfaceRetainedHomotopyEquivalence
set_option autoImplicit false

theorem original_slice_actual_original_f_h1_connector
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) : by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
        (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
        (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : E4)
          let CS : Circle → ℝ → E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → E4 := fun z =>
            OrientedSphereChart.ambientMap (finalBoundary m hm z)
          let N : Circle → E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
          let AF : Circle → E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                _root_.Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ _root_.Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
                  ∃ V : Set (Circle × (ℝ × (IF × IS))),
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Aδ ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - δ < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - δ < fS x}
                      ∃ Vg : Set (Circle × (ℝ × (IF × IS))),
                        IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, E4) J p)) ∧
                        ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ < epsF ∧ τ < epsS ∧
                          ∃ c : ℝ → ℝ × ℝ,
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < τ ∧
                              0 ≤ (c r).2 ∧ (c r).2 < τ) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                            ∃ (cF : ℝ → IF) (cS : ℝ → IS),
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H ∧
                                Function.Injective H ∧
                                (∀ p : Circle × ℝ,
                                  Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓘(ℝ)))
                                      𝓘(ℝ, E4) H p)) ∧
                                letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                                let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
                                let F : A → E4 := fun p => H (p.1, p.2.val)
                                let minusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨-1, le_rfl, by norm_num⟩
                                let plusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨1, by norm_num, le_rfl⟩
                                IsCompact (Set.univ : Set A) ∧
                                  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
                                  _root_.Topology.IsEmbedding F ∧
                                  (∀ p : A, Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) ∧
                                  (∀ z : Circle,
                                    F (z, minusEndpoint) = CS z (cS (-1)).val) ∧
                                  (∀ z : Circle,
                                    F (z, plusEndpoint) = CF z (cF 1).val) ∧
                                  0 < (cS (-1)).val ∧ 0 < (cF 1).val ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : w.surface.core.carrier),
                                    F (z, r) = v.embedding p ↔
                                      r.val = -1 ∧
                                      p = curve fS bcS (qS z, (cS (-1)).val)) ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : SF.core.carrier),
                                    F (z, r) = (FF.embedding p : E4) ↔
                                      r.val = 1 ∧
                                      p = curve fF bcF (qF z, (cF 1).val)) ∧
                                  (let aS := (cS (-1)).val
                                   let aF := (cF 1).val
                                   let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                                   let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                                   let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
                                   let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
                                   let K : Set E4 := (iF '' RF ∪ Set.range F) ∪ iS '' RS
                                   (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < aS ∧ eta0 < epsS - aS ∧
                                     let T0 : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta0) eta0, isOpen_Ioo⟩
                                     let U0 : TopologicalSpace.Opens w.surface.core.carrier :=
                                       ⟨{p | |(1 - fS p) - aS| < eta0},
                                         isOpen_lt (((continuous_const.sub fS.contMDiff.continuous).sub continuous_const).abs) continuous_const⟩
                                     ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel (Circle × ↥T0) ↥U0 ∞,
                                       (∀ p : Circle × ↥T0, (D p).val = curve fS bcS (qS p.1, aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val = 1 - (aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val ≤ 1 - aS ↔ 0 ≤ p.2.val) ∧
                                       ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
                                         ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧
                                           (V : Set ℝ) ⊆ Set.Ioo (-2 : ℝ) 0 ∧
                                           let T : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
                                           ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                                             (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = -1 ∧
                                             (∀ s : ↥T, (cS (rho s)).val = aS + s.val) ∧
                                             (∀ s : ↥T, (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧
                                               (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
                                             let lift : ↥T → ↥T0 := fun s => ⟨s.val, by
                                               obtain ⟨hslo, hshi⟩ := s.property
                                               constructor <;> linarith⟩
                                             let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
                                             ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
                                               Function.Injective G ∧
                                               (∀ p : Circle × ↥T, Function.Injective
                                                 (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p)) ∧
                                               (∀ p : Circle × ↥T, 0 ≤ p.2.val →
                                                 G p = iS (D (p.1, lift p.2)).val) ∧
                                               (∀ p : Circle × ↥T, p.2.val ≤ 0 →
                                                 ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rho p.2 : ℝ) ∧ G p = F (p.1, r)) ∧
                                               ∃ hmem : ∀ p : Circle × ↥T, G p ∈ K,
                                                 _root_.Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val)) ∧
                                   (∃ eta0F : ℝ, 0 < eta0F ∧ eta0F < aF ∧ eta0F < epsF - aF ∧
                                      let T0F : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0F) eta0F, isOpen_Ioo⟩
                                      let U0F : TopologicalSpace.Opens SF.core.carrier :=
                                        ⟨{p | |(1 - fF p) - aF| < eta0F},
                                          isOpen_lt (((continuous_const.sub fF.contMDiff.continuous).sub
                                            continuous_const).abs) continuous_const⟩
                                      ∃ DF : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
                                          (Circle × ↥T0F) ↥U0F ∞,
                                        (∀ p : Circle × ↥T0F,
                                          (DF p).val = curve fF bcF (qF p.1, aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val = 1 - (aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val ≤ 1 - aF ↔ 0 ≤ p.2.val) ∧
                                        ∃ (etaF : ℝ) (hetaF : 0 < etaF) (hetaeta0F : etaF < eta0F),
                                          ∃ VF : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ VF ∧
                                            (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
                                            let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF, isOpen_Ioo⟩
                                            ∃ rhoF : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞,
                                              (rhoF ⟨0, by constructor <;> linarith⟩ : ℝ) = 1 ∧
                                              (∀ s : ↥TF, (cF (rhoF s)).val = aF + s.val) ∧
                                              (∀ s : ↥TF,
                                                (s.val ≤ 0 ↔ (rhoF s : ℝ) ≤ 1) ∧
                                                (0 ≤ s.val ↔ (1 : ℝ) ≤ (rhoF s : ℝ))) ∧
                                              let liftF : ↥TF → ↥T0F := fun s =>
                                                ⟨s.val, by
                                                  obtain ⟨hslo, hshi⟩ := s.property
                                                  constructor <;> linarith⟩
                                              let GF : Circle × ↥TF → E4 := fun p => H (p.1, (rhoF p.2 : ℝ))
                                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ GF ∧
                                                Function.Injective GF ∧
                                                (∀ p : Circle × ↥TF, Function.Injective
                                                  (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) GF p)) ∧
                                                (∀ p : Circle × ↥TF, 0 ≤ p.2.val →
                                                  GF p = iF (DF (p.1, liftF p.2)).val) ∧
                                                (∀ p : Circle × ↥TF, p.2.val ≤ 0 →
                                                  ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rhoF p.2 : ℝ) ∧
                                                    GF p = F (p.1, r)) ∧
                                                ∃ hmemF : ∀ p : Circle × ↥TF, GF p ∈ K,
                                                  _root_.Topology.IsOpenEmbedding
                                                    (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) ∧
                                                  (∀ p : ↥RS, iS p.val ∉ Set.range GF) ∧
                                                  (∀ p : A, F p ∈ Set.range GF ↔ p.2.val ∈ (VF : Set ℝ)) ∧
                                                  (∀ p : ↥RF, iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val)) ∧
                                    let Kminus : Set E4 :=
                                      iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)}
                                    let Kplus : Set E4 :=
                                      iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val}
                                    let Sigma : Type u := ULift.{u} ↥K
                                    let iSigma : Sigma → E4 := fun p => p.down.val
                                    let jF : ULift.{u} ↥RF → Sigma := fun p =>
                                      ULift.up (⟨iF p.down.val,
                                        Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥K)
                                    let jS : ↥RS → Sigma := fun p =>
                                      ULift.up (⟨iS p.val,
                                        Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥K)
                                    let jA : ULift.{u} A → Sigma := fun p =>
                                      ULift.up (⟨F p.down,
                                        Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥K)
                                    let Uphys : Set Sigma := {p | iSigma p ∉ Kminus}
                                    let Vphys : Set Sigma := {p | iSigma p ∉ Kplus}
                                    IsCompact K ∧
                                      IsCompact Kminus ∧ IsCompact Kplus ∧
                                      Disjoint Kminus Kplus ∧
                                      CompactSpace Sigma ∧
                                      _root_.Topology.IsEmbedding iSigma ∧
                                      _root_.Topology.IsEmbedding jF ∧
                                      _root_.Topology.IsEmbedding jS ∧
                                      _root_.Topology.IsEmbedding jA ∧
                                      (∀ p : ULift.{u} ↥RF, iSigma (jF p) = iF p.down.val) ∧
                                      (∀ p : ↥RS, iSigma (jS p) = iS p.val) ∧
                                      (∀ p : ULift.{u} A, iSigma (jA p) = F p.down) ∧
                                      IsOpen Uphys ∧ IsOpen Vphys ∧
                                      (∀ p : ULift.{u} ↥RF, jF p ∈ Uphys) ∧
                                      (∀ p : ↥RS, jS p ∈ Vphys) ∧
                                      Uphys ∪ Vphys = Set.univ ∧
                                    let AMid : Set (ULift.{u} A) :=
                                      {p | -(1 / 2 : ℝ) < p.down.2.val ∧
                                        p.down.2.val < (1 / 2 : ℝ)}
                                    let Mid0 : Type :=
                                      Circle × ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
                                    let Mid : Type u := ULift.{u} Mid0
                                    let toA : Mid → ULift.{u} A := fun p =>
                                      ULift.up (p.down.1,
                                        ⟨p.down.2.val,
                                          ⟨le_trans (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ))
                                              p.down.2.property.1.le,
                                            le_trans p.down.2.property.2.le
                                              (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩⟩)
                                    let iMid : Mid → Sigma := jA ∘ toA
                                    Uphys ∩ Vphys = jA '' AMid ∧
                                      (∀ p : Mid,
                                        iSigma (iMid p) = H (p.down.1, p.down.2.val)) ∧
                                      ∃ hMid : ∀ p : Mid, iMid p ∈ Uphys ∩ Vphys,
                                        let midSurj : Mid → ↥(Uphys ∩ Vphys) :=
                                          fun p => ⟨iMid p, hMid p⟩
                                        Continuous midSurj ∧
                                          Function.Surjective midSurj ∧
                                          (∃ x0 : ↥(Uphys ∩ Vphys),
                                            ∀ x : ↥(Uphys ∩ Vphys),
                                              Nonempty (Path x0 x)) ∧
                                          ∃ (incF : C(ULift.{u} ↥RF, ↥Uphys))
                                            (retF : C(↥Uphys, ULift.{u} ↥RF)),
                                            (∀ p : ULift.{u} ↥RF, (incF p).val = jF p) ∧
                                            (incF.comp retF).Homotopic
                                              (ContinuousMap.id ↥Uphys) ∧
                                            ∃ (incS : C(↥RS, ↥Vphys))
                                              (retS : C(↥Vphys, ↥RS)),
                                              (∀ p : ↥RS, (incS p).val = jS p) ∧
                                              (incS.comp retS).Homotopic
                                                (ContinuousMap.id ↥Vphys) ∧
                                              ∃ jFcont : C(ULift.{u} ↥RF, Sigma),
                                                (∀ p : ULift.{u} ↥RF, jFcont p = jF p) ∧
                                                (HasClassicalGenus w.surface.core 0 →
                                                  Subsingleton (SurfaceHomology.H1Q ↥Vphys) ∧
                                                  Function.Surjective
                                                    (SurfaceHomology.H1Functor.map
                                                      (TopCat.ofHom jFcont)).hom) ∧
                                                let i0 : C(↥RF, SF.core.carrier) :=
                                                  ⟨Subtype.val, continuous_subtype_val⟩
                                                ∃ EF : SurfaceHomology.H1Q.{u} (ULift.{u} ↥RF) ≃ₗ[ℚ]
                                                    SurfaceHomology.H1Q.{0} SF.core.carrier,
                                                  EF.toLinearMap =
                                                    (SurfaceHomology.H1Functor.{0}.map
                                                      (TopCat.ofHom i0)).hom.comp
                                                        (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥RF).toLinearMap ∧
                                                  let TF : SurfaceHomology.H1Q.{0} SF.core.carrier →ₗ[ℚ]
                                                      SurfaceHomology.H1Q.{u} Sigma :=
                                                    (SurfaceHomology.H1Functor.{u}.map
                                                      (TopCat.ofHom jFcont)).hom.comp EF.symm.toLinearMap
                                                  (∀ c : SurfaceHomology.H1Q.{u} (ULift.{u} ↥RF),
                                                    TF (EF c) = (SurfaceHomology.H1Functor.{u}.map
                                                      (TopCat.ofHom jFcont)).hom c) ∧
                                                  (HasClassicalGenus w.surface.core 0 →
                                                    Function.Surjective TF ∧
                                                    FiniteDimensional ℚ (SurfaceHomology.H1Q.{u} Sigma) ∧
                                                    Module.finrank ℚ (SurfaceHomology.H1Q.{u} Sigma) ≤ 2)
                                   )
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, he, B, hB, hBsmooth, h0⟩ :=
    original_slice_actual_sigma_h1_cap_surjection m hm h2 w
  refine ⟨Kprime, v, e, he, B, hB, hBsmooth, ?_⟩
  intro epsF epsS IF IS zeroF zeroS qF qS CF CS q N AF AS J
  rcases h0 with ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, h1⟩
  refine ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, ?_⟩
  intro Tdelta
  rcases h1 with ⟨hTcompact, hTU, hTembedding, h2rest⟩
  refine ⟨hTcompact, hTU, hTembedding, ?_⟩
  intro Adelta
  rcases h2rest with ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, h3⟩
  refine ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, ?_⟩
  intro WF WS
  rcases h3 with ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, h4⟩
  refine ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, ?_⟩
  intro H
  rcases h4 with ⟨hHsmooth, hHinjective, hHimmersion, h5⟩
  refine ⟨hHsmooth, hHinjective, hHimmersion, ?_⟩
  intro A F minusEndpoint plusEndpoint
  rcases h5 with ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, h6⟩
  refine ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, ?_⟩
  intro aS aF RF RS iF iS K
  rcases h6 with ⟨hNegative, hPositive, h7⟩
  refine ⟨hNegative, hPositive, ?_⟩
  intro Kminus Kplus Sigma iSigma jF jS jA Uphys Vphys
  rcases h7 with ⟨hKcompact, hKminusCompact, hKplusCompact, hKDisjoint,
    hSigmaCompact, hiSigma, hjF, hjS, hJA, hJFvalue, hJSvalue, hJAEq,
    hUphys, hVphys, hjFU, hjSV, hCover, h8⟩
  refine ⟨hKcompact, hKminusCompact, hKplusCompact, hKDisjoint,
    hSigmaCompact, hiSigma, hjF, hjS, hJA, hJFvalue, hJSvalue, hJAEq,
    hUphys, hVphys, hjFU, hjSV, hCover, ?_⟩
  intro AMid Mid0 Mid toA iMid
  rcases h8 with ⟨hIntersection, hMidValue, hMid, h9⟩
  refine ⟨hIntersection, hMidValue, hMid, ?_⟩
  intro midSurj
  rcases h9 with ⟨hMidContinuous, hMidSurjective, hPaths,
    incF, retF, hIncF, hRightF, incS, retS, hIncS, hRightS,
    jFcont, hjFcont, hGr0⟩
  refine ⟨hMidContinuous, hMidSurjective, hPaths,
    incF, retF, hIncF, hRightF, incS, retS, hIncS, hRightS,
    jFcont, hjFcont, hGr0, ?_⟩
  intro i0
  have haFtau : aF < tau := by
    change (cF 1).val < tau
    rw [hcF 1]
    exact (hcBounds 1).2.1
  have haFeps : aF < epsF := haFtau.trans hTauF
  obtain ⟨rF, HF, hFixF, hLeftF, eF, heFr, heFi,
    LF, hLF, hDimF, hGenusF⟩ :=
    original_surface_retained_homotopy_equivalence SF aF haF haFeps
  have hLFmap : LF.symm.toLinearMap =
      (H1Functor.{0}.map (TopCat.ofHom i0)).hom := by
    rw [hLF]
    change (H1Functor.{0}.map (TopCat.ofHom eF.invFun)).hom = _
    rw [heFi]
  let EF : H1Q.{u} (ULift.{u} ↥RF) ≃ₗ[ℚ] H1Q.{0} SF.core.carrier :=
    (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥RF).trans LF.symm
  have hEFmap : EF.toLinearMap =
      (H1Functor.{0}.map (TopCat.ofHom i0)).hom.comp
        (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥RF).toLinearMap := by
    change LF.symm.toLinearMap.comp
      (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥RF).toLinearMap = _
    rw [hLFmap]
  refine ⟨EF, hEFmap, ?_⟩
  intro TF
  have hTFapply (c : H1Q.{u} (ULift.{u} ↥RF)) :
      TF (EF c) = (H1Functor.{u}.map (TopCat.ofHom jFcont)).hom c := by
    change (H1Functor.{u}.map (TopCat.ofHom jFcont)).hom
      (EF.symm (EF c)) = _
    rw [EF.symm_apply_apply]
  refine ⟨hTFapply, ?_⟩
  intro gr0
  obtain ⟨hVzero, hJFsurj⟩ := hGr0 gr0
  have hTFsurj : Function.Surjective TF := by
    intro z
    obtain ⟨c, hc⟩ := hJFsurj z
    exact ⟨EF c, (hTFapply c).trans hc⟩
  let BF : Module.Basis (Fin 2) ℚ (H1Q.{0} SF.core.carrier) :=
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.carrierBasis m hm
  letI : Module.Finite ℚ (H1Q.{0} SF.core.carrier) := Module.Finite.of_basis BF
  have hFinite : FiniteDimensional ℚ (H1Q.{u} Sigma) :=
    FiniteDimensional.of_surjective TF hTFsurj
  have hRank : Module.finrank ℚ (H1Q.{u} Sigma) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℚ (H1Q.{0} SF.core.carrier) :=
        LinearMap.finrank_le_finrank_of_surjective hTFsurj
      _ = 2 := by
        simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis BF)
  exact ⟨hTFsurj, hFinite, hRank⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualOriginalFH1Connector
