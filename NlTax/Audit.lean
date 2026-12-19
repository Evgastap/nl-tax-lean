import NlTax.Basic
import NlTax.Box1.Tarief
import NlTax.Box1.EigenWoning
import NlTax.Box1.Winst
import NlTax.Box1.Inkomensvoorzieningen
import NlTax.Box1.Verliezen
import NlTax.PersoonsgebondenAftrek
import NlTax.Heffingskortingen
import NlTax.Box2.AanmerkelijkBelang
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Box3.WerkelijkRendement
import NlTax.Inkomstenbelasting
import NlTax.Tests.Tarief
import NlTax.Tests.EigenWoning
import NlTax.Tests.Heffingskortingen
import NlTax.Tests.Box2
import NlTax.Tests.Box3
import NlTax.Tests.WerkelijkRendement
import NlTax.Tests.Winst
import NlTax.Tests.Inkomensvoorzieningen
import NlTax.Tests.Verliezen
import NlTax.Tests.PersoonsgebondenAftrek
import NlTax.Theorems.Tarief
import NlTax.Theorems.Heffingskortingen
import NlTax.Theorems.MarginaleDruk
import NlTax.Theorems.EigenWoning
import NlTax.Theorems.Box3
import NlTax.Theorems.WerkelijkRendement
import NlTax.Theorems.Box3Vrijstellingen
import NlTax.Theorems.Eigenwoningschuld
import NlTax.Theorems.Indexatie
import NlTax.Theorems.WerkelijkRendementExtra
import NlTax.Theorems.Box2
import NlTax.Theorems.Winst
import NlTax.Theorems.Inkomensvoorzieningen
import NlTax.Theorems.Verliezen
import NlTax.Theorems.PersoonsgebondenAftrek
import NlTax.Meta.Audit

/-! Build-time audit over every module of the library (see `NlTax.Meta.Audit`). -/

#audit_nltax
