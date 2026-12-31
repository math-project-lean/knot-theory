import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReadsItsActualProtectedWindowOrEscape

universe v

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open KnotHolonomy.FullContracts20261013

open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

def ExpectedNativeWindowB2696 : Prop :=
  ∀  (m : ℕ)
  (basisColor :
    OrthonormalBasis (Fin m) ℝ
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (selectedOrder selectedWeight : ℕ) [selectedNeZero : NeZero selectedOrder]
  (U₀ : Set E4)
  (K₀ : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
  (θ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
  (g₀ : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField)
  (A :
    ℕ →
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (J :
    ℕ →
      Fin 4 →
        Fin 4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
  (E₀ : ℝ)
      (witness32 :
      Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2))
    (input42 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness57 : ℕ → ℕ) (witness59 : ℕ) (witness61 : ℝ)
    (witness63 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness64 : ℕ → ℝ) (input67 : ℝ)
    (witness71 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness72 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ)
    (witness75 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness76 :
      ℕ ×
          KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
            selectedOrder →
        ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness80 : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness81 : ℕ)
    (witness83 :
      ↑↑witness80 →
        ℕ →
          KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombStage
            witness32)
    (witness84 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    (witness85 : witness84 ∈ witness80) (witness86 witness87 : ℕ → ℕ)
    (witness90 : ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
    (witness95 : ℕ → ℕ)
    (witness97 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit.NativeCoulombLimit
          (Metric.closedBall 0 (3 / 16)) m)
    (witness103 : ℕ → ℕ)
    (witness106 :
      Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) ×
          Option
            (ℕ ×
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
                selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    (witness110 :
      KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
        Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder))
    (witness115 :
      Option
          (ℕ ×
            KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup
              selectedOrder) →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          ↥KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
    (witness116 :
      Fin 4 →
        KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
          KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let g := (fun n => witness86 (witness87 n) + witness81) ∘ witness95
    let picked : ℕ → ℕ := g ∘ witness103
    let sourceIndex := fun n => witness57 (picked n + witness59)
    let center := fun n => witness63 (picked n)
    let radius := fun n => witness64 (picked n)
    let ψ := fun n (x : E4) => center n + radius n • x
    let q := fun n x => (radius n)^4 * e (sourceIndex n) (ψ n x)
    let centerAll : Option (ℕ × DeckGroup selectedOrder) → E4 :=
      fun i => i.elim witness84 witness71
    let p := fun i (x : E4) => input67⁻¹ • (x - centerAll i)
    let C := fun i => nativeLimitValue basisColor (witness97 i)
    let Fv := fun i x j k => input67⁻¹ ^ 2 •
      curvatureRow (fun t => C i t (p i x)) (fun d t => derivativeRow (C i t) d (p i x)) j k
    let fEnergy := fun x => coordinateTwoSquare (Fv (witness110 x) x)
    (@OriginalObservedAtlasFglobalPuncturedMassWholeType.fglobalSuffixWithActualPuncturedMass.{v}
      m basisColor selectedOrder selectedWeight selectedNeZero U₀ K₀ θ g₀ A J E₀
      witness32 input42 witness57 witness59 witness61 witness63 witness64 input67 witness71
      witness72 witness75 witness76 witness80 witness81 witness83 witness84 witness85
      witness86 witness87 witness90 witness95 witness97 witness103 witness106 witness110
      witness115 witness116) →
    protectedObservedWindow U₀ raw e q fEnergy sourceIndex ψ ∨
      Tendsto (fun n => ‖ASDGeometry.normalProjection (center n - input42)‖ / radius n) atTop atTop

theorem the_same_original_native_suffix_supplies_its_protected_window_or_escape : ExpectedNativeWindowB2696.{v} := by
  delta ExpectedNativeWindowB2696
  intro m basisColor selectedOrder selectedWeight selectedNeZero U₀ K₀ θ g₀ A J E₀
    witness32 input42 witness57 witness59 witness61 witness63 witness64 input67 witness71
    witness72 witness75 witness76 witness80 witness81 witness83 witness84 witness85
    witness86 witness87 witness90 witness95 witness97 witness103 witness106 witness110
    witness115 witness116
    raw e g picked sourceIndex center radius ψ q centerAll p C Fv fEnergy hActualAtlas
  obtain ⟨_, _, _, _, _, _, _, _, _, hAtlas117⟩ := hActualAtlas
  obtain ⟨witness118, hAtlas118⟩ := hAtlas117
  obtain ⟨_, _, _, _, _, _, _, _, _, hAtlas119⟩ := hAtlas118
  rcases hAtlas119 with hAtlas120 | hFar
  · left
    obtain ⟨witness121, hAtlas121⟩ := hAtlas120
    obtain ⟨witness122, hAtlas122⟩ := hAtlas121
    obtain ⟨_, _, _, _, _, _, _, _, _, hAtlas123⟩ := hAtlas122
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hAtlas124⟩ := hAtlas123
    obtain ⟨_, _, hAtlas125⟩ := hAtlas124
    obtain ⟨_, hAtlas126⟩ := hAtlas125
    obtain ⟨witness127, hAtlas127⟩ := hAtlas126
    obtain ⟨witness128, hAtlas128⟩ := hAtlas127
    obtain ⟨witness129, hAtlas129⟩ := hAtlas128
    obtain ⟨witness130, hAtlas130⟩ := hAtlas129
    obtain ⟨witness131, hAtlas131⟩ := hAtlas130
    obtain ⟨witness132, hAtlas132⟩ := hAtlas131
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAtlas133⟩ := hAtlas132
    obtain ⟨witness134, hAtlas134⟩ := hAtlas133
    obtain ⟨_, _, _, _, _, hAtlas135⟩ := hAtlas134
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hAtlas136⟩ := hAtlas135
    obtain ⟨witness137, hAtlas137⟩ := hAtlas136
    obtain ⟨witness138, hAtlas138⟩ := hAtlas137
    obtain ⟨witness139, hAtlas139⟩ := hAtlas138
    obtain ⟨witness140, hAtlas140⟩ := hAtlas139
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hAtlas141⟩ := hAtlas140
    obtain ⟨_, _, _, _, _, _, _, _, hAtlas142⟩ := hAtlas141
    obtain ⟨witness143, hAtlas143⟩ := hAtlas142
    obtain ⟨witness144, hAtlas144⟩ := hAtlas143
    obtain ⟨witness145, hAtlas145⟩ := hAtlas144
    obtain ⟨witness146, hAtlas146⟩ := hAtlas145
    obtain ⟨witness147, hAtlas147⟩ := hAtlas146
    obtain ⟨_, _, _, _, _, _, hAtlas148⟩ := hAtlas147
    have hAtlas150 := @hAtlas148 (1 : ℝ) (by norm_num)
    obtain ⟨witness151, hAtlas151⟩ := hAtlas150
    obtain ⟨witness152, hAtlas152⟩ := hAtlas151
    obtain ⟨witness153, hAtlas153⟩ := hAtlas152
    obtain ⟨_, _, _, _, _, _, _, hAtlas154⟩ := hAtlas153
    obtain ⟨witness155, hAtlas155⟩ := hAtlas154
    obtain ⟨_, _, _, _, _, hAtlas156⟩ := hAtlas155
    obtain ⟨witness157, hAtlas157⟩ := hAtlas156
    obtain ⟨witness158, hAtlas158⟩ := hAtlas157
    obtain ⟨witness159, hAtlas159⟩ := hAtlas158
    obtain ⟨witness160, hAtlas160⟩ := hAtlas159
    obtain ⟨witness161, hAtlas161⟩ := hAtlas160
    obtain ⟨witness162, hAtlas162⟩ := hAtlas161
    obtain ⟨witness163, hAtlas163⟩ := hAtlas162
    obtain ⟨witness164, hAtlas164⟩ := hAtlas163
    obtain ⟨_, _, _, _, _, _, _, hAtlas165⟩ := hAtlas164
    obtain ⟨witness166, hAtlas166⟩ := hAtlas165
    obtain ⟨witness167, hAtlas167⟩ := hAtlas166
    obtain ⟨_, _, _, _, _, _, _, hAtlas168⟩ := hAtlas167
    obtain ⟨witness169, hAtlas169⟩ := hAtlas168
    obtain ⟨witness170, hAtlas170⟩ := hAtlas169
    obtain ⟨_, _, _, _, _, _, hAtlas171⟩ := hAtlas170
    obtain ⟨witness172, hAtlas172⟩ := hAtlas171
    obtain ⟨witness173, hAtlas173⟩ := hAtlas172
    obtain ⟨witness174, hAtlas174⟩ := hAtlas173
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAtlas175⟩ := hAtlas174
    obtain ⟨witness176, hAtlas176⟩ := hAtlas175
    obtain ⟨witness177, hAtlas177⟩ := hAtlas176
    obtain ⟨witness178, hAtlas178⟩ := hAtlas177
    obtain ⟨_, _, hAtlas179⟩ := hAtlas178
    obtain ⟨witness180, hAtlas180⟩ := hAtlas179
    as_aux_lemma =>
      obtain ⟨_, _, hAtlas181⟩ := hAtlas180
      obtain ⟨witness182, hAtlas182⟩ := hAtlas181
      obtain ⟨witness183, hAtlas183⟩ := hAtlas182
      obtain ⟨_, _, _, _, _, _, _, hAtlas184⟩ := hAtlas183
      obtain ⟨witness185, hAtlas185⟩ := hAtlas184
      obtain ⟨witness186, hAtlas186⟩ := hAtlas185
      obtain ⟨witness187, hAtlas187⟩ := hAtlas186
      obtain ⟨_, hAtlas188⟩ := hAtlas187
      obtain ⟨_, _, _, _, _, _, _, hAtlas189⟩ := hAtlas188
      obtain ⟨witness190, hAtlas190⟩ := hAtlas189
      obtain ⟨witness191, hAtlas191⟩ := hAtlas190
      obtain ⟨witness192, hAtlas192⟩ := hAtlas191
      obtain ⟨witness193, hAtlas193⟩ := hAtlas192
      obtain ⟨witness194, hAtlas194⟩ := hAtlas193
      obtain ⟨witness195, hAtlas195⟩ := hAtlas194
      obtain ⟨witness196, hAtlas196⟩ := hAtlas195
      obtain ⟨witness197, hAtlas197⟩ := hAtlas196
      obtain ⟨witness198, hAtlas198⟩ := hAtlas197
      obtain ⟨witness199, hAtlas199⟩ := hAtlas198
      obtain ⟨witness200, hAtlas200⟩ := hAtlas199
      obtain ⟨witness201, hAtlas201⟩ := hAtlas200
      obtain ⟨witness202, hAtlas202⟩ := hAtlas201
      obtain ⟨witness203, hAtlas203⟩ := hAtlas202
      obtain ⟨witness204, hAtlas204⟩ := hAtlas203
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSmallRadius, hAtlas205⟩ := hAtlas204
      obtain ⟨Rb, hRb, _, _, hRbEnergy, hRbSmall⟩ := hSmallRadius
      have hAtlas207 := @hAtlas205 Rb hRb.1
      obtain ⟨witness208, hAtlas208⟩ := hAtlas207
      obtain ⟨witness209, hAtlas209⟩ := hAtlas208
      obtain ⟨_, _, _, _, hAtlas210⟩ := hAtlas209
      have hAtlas212 := @hAtlas210 hRb.2.le hRbEnergy
      obtain ⟨witness213, hAtlas213⟩ := hAtlas212
      obtain ⟨witness214, hAtlas214⟩ := hAtlas213
      obtain ⟨witness215, hAtlas215⟩ := hAtlas214
      obtain ⟨witness216, hAtlas216⟩ := hAtlas215
      obtain ⟨witness217, hAtlas217⟩ := hAtlas216
      obtain ⟨witness218, hAtlas218⟩ := hAtlas217
      obtain ⟨_, _, _, hAtlas219⟩ := hAtlas218
      obtain ⟨witness220, hAtlas220⟩ := hAtlas219
      obtain ⟨witness221, hAtlas221⟩ := hAtlas220
      obtain ⟨witness222, hAtlas222⟩ := hAtlas221
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAtlas223⟩ := hAtlas222
      have hAtlas224 := @hAtlas223 hRbSmall
      obtain ⟨_, _, hAtlas225⟩ := hAtlas224
      obtain ⟨witness226, hAtlas226⟩ := hAtlas225
      obtain ⟨_, _, _, _, hAtlas227⟩ := hAtlas226
      obtain ⟨witness228, hAtlas228⟩ := hAtlas227
      obtain ⟨witness229, hAtlas229⟩ := hAtlas228
      obtain ⟨witness230, hAtlas230⟩ := hAtlas229
      obtain ⟨_, _, _, hAtlas231⟩ := hAtlas230
      obtain ⟨witness232, hAtlas232⟩ := hAtlas231
      obtain ⟨witness233, hAtlas233⟩ := hAtlas232
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hAtlas234⟩ := hAtlas233
      obtain ⟨_, _, _, hAtlas235⟩ := hAtlas234
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAtlas236⟩ := hAtlas235
      obtain ⟨_, _, hAtlas237⟩ := hAtlas236
      obtain ⟨realCore, hAtlas238⟩ := hAtlas237
      obtain ⟨complexCore, hAtlas239⟩ := hAtlas238
      obtain ⟨_, _, _, _, _, _, _, _, hUnitaryAndRest⟩ := hAtlas239
      obtain ⟨hUnitary, hAtlas240⟩ := hUnitaryAndRest
      as_aux_lemma =>
        obtain ⟨witness241, hAtlas241⟩ := hAtlas240
        obtain ⟨_, _, _, hCoreAndRest⟩ := hAtlas241
        obtain ⟨hSameCore, hAtlas242⟩ := hCoreAndRest
        obtain ⟨witness243, hAtlas243⟩ := hAtlas242
        obtain ⟨determinant, hAtlas244⟩ := hAtlas243
        obtain ⟨_, _, _, _, hAtlas245⟩ := hAtlas244
        obtain ⟨selectedBundle, hAtlas246⟩ := hAtlas245
        obtain ⟨hPhysicalBundle, hAtlas247⟩ := hAtlas246
        obtain ⟨selectedConnection, hAtlas248⟩ := hAtlas247
        obtain ⟨hA, hAtlas249⟩ := hAtlas248
        obtain ⟨hC, hAtlas250⟩ := hAtlas249
        obtain ⟨hPhysicalConnection, hConnectionRest⟩ := hAtlas250
        obtain ⟨⟨_, _, _, _, hWindow⟩, _⟩ := hConnectionRest
        exact hWindow
  · exact Or.inr hFar.1

end KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReadsItsActualProtectedWindowOrEscape
